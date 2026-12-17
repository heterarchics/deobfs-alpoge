import Proofs.orbit_independence_filtration
import Proofs.p_adic_norm_integral
import Proofs.fixed_set_eigenspace
import Proofs.algebraic_independence_transfer

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.nilpotent_exponential_bounds
open Matrix almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.p_adic_complete_regular almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.L IsUltrametricDist adic_norm_subgroup_structure orbit_independence_and_filtration almost_complex_lattice_automorphic.galois_descent_framework.K
open W (integrality_conditions_main irreducibility_and_nonzero)
open matrix_quadratic_form_bounds.F (height_bound_implications adjoin_range_T subharmonic_constancy domain_regular_axiom ring_like_structure_on_relation is_irreducible_component_irreducible_component_dimension_3 dim)
variable {l : ℕ} [Fact l.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {M a b B : ℕ} {ε : sq_matrix D.n ℚ_[l]} {n : ℕ} {A u v : sq_matrix n ℚ_[l]} {s t : ℚ_[l]}

def ex (A : sq_matrix n ℚ_[l]) (s : ℚ_[l]) : sq_matrix n ℚ_[l] := IsNilpotent.exp (s • A)
theorem exp_addition_formula (h : IsNilpotent A) (s t : ℚ_[l]) : ex A (s + t) = ex A s * ex A t := by
  rw [ex, add_smul]
  exact IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)
theorem complex_exponential_at_zero_equals_one : ex A 0 = 1 := by rw [ex, zero_smul, IsNilpotent.exp_zero]
theorem ex_negation_inverse (h : IsNilpotent A) (e : s + t = 0) : ex A s * ex A t = 1 := by rw [← exp_addition_formula h, e, complex_exponential_at_zero_equals_one]
theorem ex_mul_of_mem (h : IsNilpotent A) (e : A * (A * u) = 0) : ex A s * u = u + s • (A * u) := by
  obtain ⟨k, h⟩ := h
  rw [ex, IsNilpotent.exp_eq_sum (k := k + 2) (by rw [smul_pow, pow_add A, h, zero_mul, smul_zero]), Finset.sum_mul, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
      rw [smul_pow, pow_succ A, pow_succ A, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, e]; simp]
  simp [add_comm]
theorem ex_plus_one_le_2n_plus_51 (h : IsNilpotent A) : ∃ c : ℕ, ∀ (b : ℕ) s, ‖s‖ ≤ (l : ℝ) ^ b → ‖ex A s‖ ≤ (l : ℝ) ^ (c * (b + 1)) := by
  obtain ⟨k, h⟩ := h
  obtain ⟨c, e⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range k, ‖(i.factorial : ℚ)⁻¹ • A ^ i‖) (height_one_inv_le_two (l := l))
  refine ⟨c + k, fun b s p => ?_⟩
  rw [ex, IsNilpotent.exp_eq_sum (k := k) (by rw [smul_pow, h, smul_zero])]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i m => ?_
  rw [smul_pow, smul_comm, norm_smul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) p i) ((Finset.single_le_sum (fun _ _ => norm_nonneg _) m).trans e.le)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ height_one_inv_le_two.le (by nlinarith [Finset.mem_range.1 m, Nat.zero_le (c * b)])
theorem nilpotent_exp_norm_converse (h : IsNilpotent A) (z : A ≠ 0) : ∃ c : ℕ, ∀ s, ‖ex A s‖ ≤ 1 → ‖s‖ ≤ (l : ℝ) ^ c := by
  obtain ⟨k, p, q⟩ : ∃ k, A * A ^ k ≠ 0 ∧ A * (A * A ^ k) = 0 := by_contra fun c => by
    obtain ⟨k, h⟩ := h
    have : ∀ k, A * A ^ k ≠ 0 := fun k => k.rec (by simpa using z) fun k i e => c ⟨k, i, by rwa [pow_succ'] at e⟩
    exact this k (by rw [h, mul_zero])
  obtain ⟨c, e⟩ := pow_unbounded_of_one_lt (‖A ^ k‖ / ‖A * A ^ k‖) (height_one_inv_le_two (l := l))
  refine ⟨c, fun s m => le_trans ((le_div_iff₀ (norm_pos_iff.2 p)).2 ?_) e.le⟩
  rw [← norm_smul, ← sub_eq_iff_eq_add'.2 (ex_mul_of_mem h q), sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) m)) (norm_neg _).le)
theorem unit_norm_le_one (h : ‖u - 1‖ < 1) : ‖u‖ ≤ 1 := (unit_near_one_has_bounded_inverse h).elim fun _ p => p.2.1
theorem norm_mul_close_to_one (h : ‖u - 1‖ < 1) (h' : ‖v - 1‖ < 1) : ‖u * v - 1‖ < 1 := by
  rw [show u * v - 1 = u * (v - 1) + (u - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt (((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unit_norm_le_one h))).trans_lt h') h)
theorem K_analytic_inv (h : ‖u - 1‖ < 1) (e : u * v = 1) : ‖v - 1‖ < 1 := by
  obtain ⟨w, p, -, q⟩ := unit_near_one_has_bounded_inverse h
  obtain rfl : w = v := by rw [← mul_one w, ← e, ← mul_assoc, mul_eq_one_comm.1 p, one_mul]
  rw [norm_sub_rev, show 1 - w = (u - 1) * w by rw [sub_mul, p, one_mul]]
  exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) q)).trans_lt h
variable (o : base_change_data D M ε) {A : sq_matrix D.n ℚ_[l]} (h : IsNilpotent A)
def derivation_approximation_framework (b B : ℕ) : Subgroup (unit_subgroup o) where
  carrier := {g | ∃ s, (‖s‖ ≤ (l : ℝ) ^ b ∧ ‖s‖ ≤ (l : ℝ) ^ B) ∧ ∀ t, ‖t‖ ≤ (l : ℝ) ^ B → ‖ex A (-t) * Q o g * ex A (s + t) - 1‖ < 1}
  one_mem' := ⟨0, by simp, fun t _ => by rw [map_one, mul_one, ex_negation_inverse h (by ring), sub_self, norm_zero]; exact one_pos⟩
  mul_mem' := fun {g g'} ⟨s, p, q⟩ ⟨s', p', q'⟩ => ⟨s' + s, ⟨(norm_add_le_max _ _).trans (max_le p'.1 p.1),
    (norm_add_le_max _ _).trans (max_le p'.2 p.2)⟩, fun t m => by
      have := norm_mul_close_to_one (q t m) (q' (s + t) ((norm_add_le_max _ _).trans (max_le p.2 m)))
      rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex A (s + t)), ex_negation_inverse h (by ring), mul_one, mul_assoc _ (Q o g), ← map_mul,
        ← add_assoc] at this⟩
  inv_mem' := fun {g} ⟨s, p, q⟩ => ⟨-s, by simpa using p, fun t m => K_analytic_inv (q (-s + t) ((norm_add_le_max _ _).trans
    (max_le (by simpa using p.2) m))) (by
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (ex A (s + _)), ex_negation_inverse h (by ring), mul_one, mul_assoc _ (Q o g), ← map_mul,
        mul_inv_cancel, map_one, mul_one, ex_negation_inverse h (by ring)])⟩
theorem bounded_approx_subgroup_mem_extract {g : unit_subgroup o} (m : g ∈ derivation_approximation_framework o h b B) : ∃ s, ‖s‖ ≤ (l : ℝ) ^ b ∧ ‖s‖ ≤ (l : ℝ) ^ B ∧ ‖Q o g * ex A s - 1‖ < 1 :=
  m.imp fun s p => ⟨p.1.1, p.1.2, by simpa [complex_exponential_at_zero_equals_one] using p.2 0 (by simp)⟩
theorem cone_module_from_family (property_B_monotone_in_R : nilpotent_exp_approximation) (c : is_constructible_curve D) (M0 : 0 < M) {Z : vec_2 D.n ℚ_[l]} (z : ε *ᵥ Z = Z) (h : IsNilpotent (ad D.L ℚ_[l] Z)) (z0 : Z ≠ 0) :
    ∃ c : ℕ, ∀ b B, b + c ≤ B → ∃ α : Fin (l ^ b) → unit_subgroup o, (∀ j, α j ∈ derivation_approximation_framework o h (b + c) B) ∧
      ∀ j j', α j * (α j')⁻¹ ∈ local_data_structure_weight_decomposition_proximity o 1 → j = j' := by
  obtain ⟨c₀, e₀⟩ := ex_plus_one_le_2n_plus_51 h
  obtain ⟨c₁, e₁⟩ := nilpotent_exp_norm_converse h fun e => z0 (ad_L_injective_char_zero D.mem (e.trans (map_zero (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[l])).symm))
  have p0 := zero_lt_one.trans (height_one_inv_le_two (l := l))
  have kappa_injective : ad D.L ℚ_[l] Z * (1 - ε) = 0 := ext_iff_mulVec.2 fun x => by
    rw [mul_sub, mul_one, ← o.pl.1.2.1, sub_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, mulVec_mulVec, o.pl.1.2.1, ← mulVec_mulVec, z,
      sub_self, zero_mulVec]
  have matrix_right_inverse : ∀ s, ex (ad D.L ℚ_[l] Z) s * (1 - ε) = 1 - ε := fun s => by rw [ex_mul_of_mem h (by rw [kappa_injective, mul_zero]), kappa_injective, smul_zero, add_zero]
  have matrix_left_inverse : ∀ B s, ‖s‖ ≤ (l : ℝ) ^ B → ∃ g : unit_subgroup o, ∀ t, ‖t‖ ≤ (l : ℝ) ^ B →
      ‖ex (ad D.L ℚ_[l] Z) (-t) * Q o g * ex (ad D.L ℚ_[l] Z) (s + t) - 1‖ < 1 := fun B s p => by
    obtain ⟨R, height_zero_real, hR⟩ : ∃ R > 0, ∀ s, ‖s‖ ≤ (l : ℝ) ^ B → ‖ex (ad D.L ℚ_[l] Z) s‖ ≤ R := ⟨_, by positivity, e₀ B⟩
    have e : ad D.L ℚ_[l] (-s • Z) = -s • ad D.L ℚ_[l] Z := map_smul (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[l]) _ _
    obtain ⟨α, m, q⟩ := property_B_monotone_in_R D l M (-s • Z) c M0 o.distance_bound_for_approximants_probabilistic_independence_bounds (e ▸ h.smul _) (2 * R * R)⁻¹ (by positivity)
    rw [e] at q
    have k : ∀ t, ‖t‖ ≤ (l : ℝ) ^ B → ‖ex (ad D.L ℚ_[l] Z) (-t) * le_pow_base_bound ℚ_[l] α * ex (ad D.L ℚ_[l] Z) (s + t) - 1‖ < 1 := fun t x => by
      rw [← ex_negation_inverse h (show -t + -s + (s + t) = 0 by ring), exp_addition_formula h (-t), ← sub_mul, ← mul_sub]
      refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul (hR _ (by rwa [norm_neg])) ((matrix_norm_lt_iff_entries_lt (by positivity)).2 q).le (norm_nonneg _) height_zero_real.le)
        (hR _ ((norm_add_le_max _ _).trans (max_le p x))) (norm_nonneg _) (by positivity))).trans_lt ?_
      field_simp; norm_num
    have i : le_pow_base_bound ℚ_[l] α * le_pow_base_bound ℚ_[l] α⁻¹ = 1 := by rw [← map_mul, mul_nonsing_inv _ (det_unit_of (member_implies_condition m)), map_one]
    have y := k 0 (by simp)
    have y' := k (-s) (by rwa [norm_neg])
    rw [neg_zero, complex_exponential_at_zero_equals_one, one_mul, add_zero] at y
    rw [neg_neg, add_neg_cancel, complex_exponential_at_zero_equals_one, mul_one] at y'
    replace y' := K_analytic_inv y' (v := le_pow_base_bound ℚ_[l] α⁻¹ * ex (ad D.L ℚ_[l] Z) (-s)) (by
      rw [← mul_assoc, mul_assoc _ _ (le_pow_base_bound _ α⁻¹), i, mul_one, ex_negation_inverse h (by ring)])
    obtain ⟨g, rfl⟩ := mk o ((membership_iff_norm_conditions o.pl).2 ⟨m, by
      rw [o.mapped_G_satisfies_condition m, ← matrix_right_inverse s, ← mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_one₀ (unit_norm_le_one y) (norm_nonneg _) (fin_castAdd_ne_natAdd o.pl)), by
      rw [o.mapped_G_satisfies_condition (inverse_closed_in m), ← matrix_right_inverse (-s), ← mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_one₀ (unit_norm_le_one y') (norm_nonneg _) (fin_castAdd_ne_natAdd o.pl))⟩)
    exact ⟨g, k⟩
  refine ⟨c₁, fun b B e => ?_⟩
  have nz : ∀ z : ℤ, ‖(z : ℚ_[l]) / l ^ (b + c₁)‖ = ‖(z : ℚ_[l])‖ * l ^ (b + c₁) := fun z => by
    rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  have n1 : ∀ z : ℤ, ‖(z : ℚ_[l]) / l ^ (b + c₁)‖ ≤ l ^ (b + c₁) := fun z =>
    (nz z).trans_le (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one z))
  choose g hg using fun j : Fin (l ^ b) => matrix_left_inverse B _ ((n1 j).trans (pow_le_pow_right₀ height_one_inv_le_two.le e))
  refine ⟨g, fun j => ⟨_, ⟨n1 j, (n1 j).trans (pow_le_pow_right₀ height_one_inv_le_two.le e)⟩, hg j⟩, fun j j' m => ?_⟩
  have y := hg j 0 (by simp)
  have y' := hg j' 0 (by simp)
  rw [neg_zero, complex_exponential_at_zero_equals_one, one_mul, add_zero] at y y'
  have := e₁ (-(((j : ℤ) : ℚ_[l]) / l ^ (b + c₁)) + ((j' : ℤ) : ℚ_[l]) / l ^ (b + c₁)) (by
    have := unit_norm_le_one (norm_mul_close_to_one (norm_mul_close_to_one (K_analytic_inv y (v := ex _ (-_) * Q o (g j)⁻¹) (by
      rw [← mul_assoc, mul_assoc (Q o _), ex_negation_inverse h (add_neg_cancel _), mul_one, ← map_mul, mul_inv_cancel, map_one]))
      ((mem_open_subgroup_iff_norm_bound.1 m).trans_lt (inv_lt_one_of_one_lt₀ (by simpa using height_one_inv_le_two (l := l))))) y')
    rwa [mul_assoc _ (Q o (g j)⁻¹), ← map_mul, inv_mul_cancel_left, ← mul_assoc, mul_assoc _ (Q o (g j')⁻¹), ← map_mul,
      inv_mul_cancel, map_one, mul_one, ← exp_addition_formula h] at this)
  rw [neg_add_eq_sub, ← sub_div, ← Int.cast_sub, nz, pow_add, ← mul_assoc, mul_le_iff_le_one_left (by positivity),
    ← le_div_iff₀ (by positivity), one_div, ← inv_pow, ← Padic.norm_p (p := l)] at this
  have := Int.eq_zero_of_abs_lt_dvd (dvd_map this) (by
    have := j.2; have := j'.2
    rw [← Nat.cast_pow, abs_lt]; omega)
  omega
theorem sub_fin_succ (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (ch : group_action_analytic_solution.domain_topology_conditions) (mul_e2_eq_self : divisibility_base_property) (al : master_axioms) (n1 : height_bound_implications) (proj_second_component : domain_regular_axiom) (M0 : 0 < M) (block_matrix_type : 3 ∣ M * l) :
    ∃ T : structure_equiv_lift (unit_subgroup o) (vec_2 D.n ℝ), T.Ω = D.X ∧ T.structure_factorization_bound = structure_factorization_bound o ∧ ∀ a, T.Γ a = local_data_structure_weight_decomposition_proximity o (a + 1) ∧ T.F a = F_S_inverse D (D.tag_of (M * l ^ (a + 1))) ∧
      T.vector_weight_support a T.Ω ∧ T.good_dim a T.Ω = W.derivation_as_end D := by
  obtain ⟨c, -⟩ := ch D
  have m0 : ∀ a, 0 < M * l ^ (a + 1) := fun a => Nat.mul_pos M0 (pow_pos one_le_pow_2 _)
  have ad_J_is_idempotent_cubed : ∀ a, 3 ∣ M * l ^ (a + 1) := fun a => block_matrix_type.trans (mul_dvd_mul_left _ (dvd_pow_self _ a.succ_ne_zero))
  choose r θ 𝒯 b using fun a => mul_e2_eq_self D _ (m0 a) (ad_J_is_idempotent_cubed a)
  choose k G using fun a => etale_subring_valuation.existence_of_k_zero_for_base (b a)
  have e : ∀ (g : unit_subgroup o) γ, int_vec_to_rat γ = g.1.1 → (∀ x, g • x = multiplicative_action_instance γ x) ∧ (map_to_real_x g.1.1).map Complex.ofReal = γ.1.map Int.cast := fun g γ p =>
    ⟨fun x => (congrArg (integrality_conditions_main · x) p).symm.trans (of_scalar_gamma γ x), p ▸ Matrix.ext fun _ _ => by simp [map_to_real_x, int_vec_to_rat]⟩
  have F : ∀ a, equivariant_function_space D.X (fun g : unit_subgroup o => D.twisted_determinant ((map_to_real_x g.1.1).map Complex.ofReal)) (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D) (local_data_structure_weight_decomposition_proximity o a) = F_S_inverse D (D.tag_of (M * l ^ a)) := fun a =>
    funext fun k => Set.ext fun f => and_congr_right fun _ => ⟨fun p γ m x q => by
      obtain ⟨g, u, v⟩ := gamma_maps_into_open_subgroup (o := o) m
      rw [← (e g γ v.symm).1, ← (e g γ v.symm).2]; exact p g u x q, fun p g m x q => by
      obtain ⟨γ, u, v⟩ := mem_open_subgroup_iff_gamma.1 m
      beta_reduce; rw [(e g γ v).1, (e g γ v).2]; exact p γ u x q⟩
  refine ⟨⟨D.X, fun a => local_data_structure_weight_decomposition_proximity o (a + 1), structure_factorization_bound o, _, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D, r, θ, 𝒯, k, fun g x => matvec_mem_S (lift_map_ring_equiv_compat g), fun g h x m =>
    (cocycle_property cn (rational_matrix_to_real_group (lift_map_ring_equiv_compat h)) m).imp_right fun p => Eq.trans ?_ (p _), fun a b e g m => ?_, fun _ _ => open_sub_monotone, fun _ _ => congruent_subgroup_inv_closed,
    fun _ _ _ p _ => congruent_subgroup_mul p, divisibility_property_univ, fun r a b e g p _ => conjugate_in_open_subgroup (by omega) p, fun r a => finite_coset_covering r _, fun g m x p q => ?_,
    fun g k f => preserves_function_space cn lie_algebra_property_instance lie_instance c (rational_matrix_to_real_group (lift_map_ring_equiv_compat g)), fun a => (F _).symm ▸ G a, fun a x p y q u => ?_, n1, proj_second_component⟩,
    rfl, rfl, fun a => ⟨rfl, F _, ?_⟩⟩
  · exact congrArg (D.twisted_determinant · x) ((congrArg (Matrix.map · Complex.ofReal) (rat_det_mul _ _)).trans (Matrix.map_mul (f := Complex.ofRealHom)))
  · simpa using conjugate_in_open_subgroup (a := a + 1) (by omega) (open_sub_monotone (one_mem (local_data_structure_weight_decomposition_proximity o 0))) m
  · obtain ⟨γ, u, v⟩ := mem_open_subgroup_iff_gamma.1 m
    rw [etale_subring_valuation.action_separates_elements (set_antitone_in_M (ad_J_is_idempotent_cubed 0) u) (one_mem _) p (by rw [← (e g γ v).1, q, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one])] at v
    exact Subtype.ext (Units.ext (v.symm.trans gl_int_to_matrix_R_one))
  · obtain ⟨γ, v, w⟩ := ((b a).sep x p y q).1 u
    obtain ⟨g, s, t⟩ := gamma_maps_into_open_subgroup (o := o) v
    exact ⟨g, s, w.trans ((e g γ t.symm).1 x).symm⟩
  · have t := al D _ _ _ _ (m0 a) (ad_J_is_idempotent_cubed a) (b a) ⊤ D.y₀ ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
    rwa [show jet_universe_contains_special_set (D.tag_of _) (D.shifted_set ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact scaled_sum_in_lattice g n.1)
      fun y n => etale_subring_valuation.element_in_closure ⟨n, mem_real_span_top⟩, data_bundle_almost_complex_lattice_automorphic.product_height, inf_eq_right.2 fun _ _ => mem_real_span_top] at t
theorem level_set_measure_identity (W : Set (vec_2 D.n ℝ)) : galois_span (local_data_structure_weight_decomposition_proximity o a) W = jet_universe_contains_special_set (D.tag_of (M * l ^ a)) W := Set.ext fun _ =>
  ⟨fun ⟨g, m, x, p, e⟩ => let ⟨γ, u, v⟩ := mem_open_subgroup_iff_gamma.1 m; ⟨γ, u, x, p, e.trans ((congrArg (integrality_conditions_main · x) v).symm.trans (of_scalar_gamma γ x))⟩,
    fun ⟨γ, m, x, p, e⟩ => let ⟨g, u, v⟩ := gamma_maps_into_open_subgroup (o := o) m; ⟨g, u, x, p, e.trans ((congrArg (integrality_conditions_main · x) v).trans (of_scalar_gamma γ x)).symm⟩⟩

theorem main_bounded_result (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (ch : group_action_analytic_solution.domain_topology_conditions) (mul_e2_eq_self : divisibility_base_property) (al : master_axioms) (n1 : height_bound_implications) (matrix_right_inverse : adjoin_range_T) (matrix_left_inverse : subharmonic_constancy) (proj_second_component : domain_regular_axiom) (sp : transfer_structure_congruence.step_2_commutator_property) (property_B_monotone_in_R : nilpotent_exp_approximation)
    (ul : E7.commutativity_condition) (fin2_to_int_embedding : base_case_zero_polys) (mem_A_j_div_mem_A_j : independence_union_theorem) (bdd : refinement_generator_step) : nilpotent_element_bound := by
  intro D l _ M ε s_iota_equals_s_e_iota block_matrix_type co weight_div_mul_left pl Z w r z Δ E hx integer_matrix_one z0 h
  have o : base_change_data D M ε := ⟨co, pl, ul D l M Fact.out block_matrix_type co⟩
  have choice_q_H_pi_bound := (Fact.out : l.Prime).two_le
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := sub_fin_succ o cn ch mul_e2_eq_self al n1 proj_second_component (by omega) weight_div_mul_left
  obtain ⟨c, fx⟩ := adic_norm_subgroup_structure.of_lb_and (o := o) hx
  obtain ⟨S, hS⟩ := T.fin c 0
  obtain ⟨c₀, e₀⟩ := ex_plus_one_le_2n_plus_51 h
  obtain ⟨c₁, e₁⟩ := cone_module_from_family o property_B_monotone_in_R (implies_E sp s_iota_equals_s_e_iota) (by omega) integer_matrix_one h z0
  have m0 : ∀ a, 0 < M * l ^ (a + 1) := fun a => by positivity
  have l_fixes_vector_c : ∀ k f, D.symplectic_change_of_basis 3 k f → f ∈ T.F 0 k := fun k f p => (sum_bounded_by_next_growth 0).2.1 ▸ etale_subring_valuation.subset_reverses_with_subgroup_order (set_antitone_in_M (by simpa using weight_div_mul_left)) p
  have w_is_grade_zero := E.pos.2.2.2.1
  have structured_filtration_data : structured_filtration_data T z w := ⟨w_is_grade_zero, fun i => l_fixes_vector_c _ _ (E.theta_specialization i), fun y n => Function.ne_iff.1 fun e : z y = 0 => (E.uniform_bound_product_norm y (t1 ▸ n)).elim
    fun a h => h.1 (by rw [e, dotProduct_zero]), fun a k f p => by
      rw [(sum_bounded_by_next_growth a).2.1] at p
      exact t1 ▸ (E.int _ k f (m0 a) p).imp fun P u => ⟨u.1, fun m => (u.2.1 m).1, u.2.2⟩,
    fun _ _ _ _ _ _ _ _ _ _ G i v w a _ b c => scaled_convexity_bound.independence_transfer_via_multivariate G i v w a b c, matrix_right_inverse, matrix_left_inverse⟩
  have e2_matrix_product : ∀ a W, T.vector_weight_support a W → vector_weight_support D (M * l ^ (a + 1)) W := fun a W s => by
    have : ∀ Y, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X {f | ∃ k, D.symplectic_change_of_basis (M * l ^ (a + 1)) k f} Y ↔ T.compatible_subring_structure a Y := fun Y => by
      rw [structure_equiv_lift.separation_iff_pointwise, etale_subring_valuation.separation_property_iff, (sum_bounded_by_next_growth a).2.1, t1]
      exact and_congr_right fun _ => forall₃_congr fun _ _ _ => ⟨fun ⟨f, ⟨k, p⟩, q⟩ => ⟨k, f, p, q⟩, fun ⟨k, f, p, q⟩ => ⟨f, ⟨k, p⟩, q⟩⟩
    exact ⟨(this _).2 s.1, s.2.1, fun Y Y' p q => s.2.2 Y Y' ((this _).1 p) ((this _).1 q)⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * S.card * ((W.derivation_as_end D).factorial * (2 * w + 1) ^ W.derivation_as_end D) * Δ * M ^ D.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = K + (4 * c₀ + 1) * D.n ^ 2 + W.derivation_as_end D ^ 2 + c₁ + 1 := ⟨_, rfl⟩
  refine ⟨(l + (1 + 2 * w)) * C ^ (W.derivation_as_end D + 1), fun y v f B gy hf ⟨x, x1, c0_prime_bound⟩ adic_complete_add_hom_zero => ?_⟩
  obtain ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ : ∃ m, 0 < m ∧ (v + w) * w + 1 < l ^ m ∧ l ^ m ≤ (v + 2) ^ (l + (1 + 2 * w)) := by
    refine ⟨_, Nat.succ_pos _, Nat.lt_pow_succ_log_self choice_q_H_pi_bound _, ?_⟩
    have p : ∀ k, k + 1 ≤ (v + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
    rw [Nat.pow_succ', pow_add, pow_add, pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul (by linarith [p l]) ((Nat.pow_log_le_self _ (by omega)).trans (le_trans (by nlinarith [Nat.zero_le (v * w * w)])
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (p w) (p w)))))
  rw [pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left ad_J_is_idempotent_cubed _)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right one_le_pow_2 (not_lt.1 fun lt => ?_)
  have monomial_to_poly : Monotone fun i => m * C ^ i := fun _ _ e => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) e)
  obtain ⟨j, ring_int_embedding⟩ := structured_filtration_data.ne x (t1 ▸ x1)
  obtain ⟨i, id, H⟩ := vanishing_on_subgroup_implies_cardinality_bound structured_filtration_data (t2 ▸ fx) hS fin2_to_int_embedding (d := W.derivation_as_end D) (Δ := fun a => Δ * (M * l ^ (a + 1)) ^ D.n ^ 2) (ℓ := fun i => c₀ * (m * C ^ i + 1))
    (U := fun i => derivation_approximation_framework o h (m * C ^ i) B) (y := y) (fun a R d C Y e δ => etale_subring_valuation.six_zero_instance mem_A_j_div_mem_A_j (T.product_height a) R)
    (fun a => ⟨(sum_bounded_by_next_growth a).2.2.1, (sum_bounded_by_next_growth a).2.2.2, fun k f p => by_contra fun n => by
      rw [(sum_bounded_by_next_growth a).2.1] at p
      rw [t1] at n
      exact (E.dim _ k _ f (m0 a) p (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt
        (Nat.lt_succ_self _)⟩)
    (fun a b e g p => p.imp fun s q => ⟨⟨q.1.1.trans (pow_le_pow_right₀ height_one_inv_le_two.le (monomial_to_poly e)), q.1.2⟩, q.2⟩) (fun i g p => by
      have k : ∀ g ∈ derivation_approximation_framework o h (m * C ^ i) B, ‖Q o g‖ ≤ (l : ℝ) ^ (c₀ * (m * C ^ i + 1)) := fun g p => by
        obtain ⟨s, u, -, t⟩ := bounded_approx_subgroup_mem_extract o h p
        rw [← mul_one (Q o g), ← ex_negation_inverse h (add_neg_cancel s), ← mul_assoc]
        exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (unit_norm_le_one t)).trans (e₀ _ _ (by rwa [norm_neg])))
      exact t2 ▸ ⟨k g p, k _ (inv_mem p)⟩)
    ((T.product_height 0).to_onnf_abbrev.mul _ _ _ (l_fixes_vector_c _ _ hf) _ (structured_filtration_data.theta_specialization j)) (by omega) ⟨x, t1 ▸ x1, mul_ne_zero c0_prime_bound ring_int_embedding⟩ (t1 ▸ gy.1) (fun g p =>
      let ⟨s, _, u, t⟩ := bounded_approx_subgroup_mem_extract o h p; mul_eq_zero_of_left (adic_complete_add_hom_zero s _ g.2.1 u ((matrix_norm_lt_iff_entries_lt one_pos).1 t)) _) fun g a W s p n => by
      obtain ⟨r, q⟩ := (compactness_criterion (o := o)).1 (bdd D l M ε s_iota_equals_s_e_iota block_matrix_type co weight_div_mul_left pl _ a W (scalar_action_preserves_property g gy) (e2_matrix_product a W s) p (t1 ▸ n))
      refine ⟨r, fun α N B e s' u u' t => t2 ▸ q α ⟨N - a, B, ?_, ?_, Set.image_subset_iff.2 t⟩⟩
      · rw [show a + 1 + (N - a) = N + 1 by omega]; exact e2_matrix_product N B s'
      · rw [← level_set_measure_identity o, ← (sum_bounded_by_next_growth a).1]
        exact Set.Subset.antisymm ((galois_span_le le_rfl (u.trans subset_of_orbit)).trans (structure_equiv_lift.orbit_closure_subset s.1)) u'
  obtain ⟨b, hb⟩ : ∃ b, b = m * C ^ i := ⟨_, rfl⟩
  have bound_iterated : m ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  obtain ⟨b', e⟩ : ∃ b', b * C = (K + (2 * (c₀ * (b + 1)) + 1) * D.n ^ 2 + m * W.derivation_as_end D ^ 2 + b') + c₁ := by
    obtain ⟨b', e⟩ := Nat.exists_eq_add_of_le (show K + (2 * (c₀ * (b + 1)) + 1) * D.n ^ 2 + m * W.derivation_as_end D ^ 2 + c₁ ≤ b * C by
      have := Nat.mul_le_mul_right (D.n ^ 2) (show 2 * (c₀ * (b + 1)) + 1 ≤ b * (4 * c₀ + 1) by nlinarith)
      have := Nat.mul_le_mul_right (W.derivation_as_end D ^ 2) bound_iterated
      have := Nat.le_mul_of_pos_left (K + c₁) (show 0 < b by omega)
      rw [hC]; nlinarith)
    exact ⟨b', by omega⟩
  have e' : m * C ^ (i + 1) = b * C := by rw [hb, pow_succ, mul_assoc]
  obtain ⟨α, a1, a2⟩ := e₁ _ B ((e'.trans e).ge.trans ((monomial_to_poly (Nat.succ_le_succ id)).trans lt.le))
  refine (H _ α (by rwa [e', e]) (by rwa [(sum_bounded_by_next_growth 0).1])).not_gt ?_
  calc _ = K * l ^ ((2 * (c₀ * (b + 1)) + 1) * D.n ^ 2) * ((v + w) * w + 1) ^ W.derivation_as_end D ^ 2 := by rw [hK, ← hb, mul_pow, pow_mul]; ring
    _ < l ^ K * l ^ ((2 * (c₀ * (b + 1)) + 1) * D.n ^ 2) * (l ^ m) ^ W.derivation_as_end D ^ 2 := Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self choice_q_H_pi_bound) (by positivity)) (Nat.pow_le_pow_left double_poly_map.le _) (by positivity)
    _ ≤ _ := by rw [← pow_mul, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right one_le_pow_2 (Nat.le_add_right _ _)

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.nilpotent_exponential_bounds
