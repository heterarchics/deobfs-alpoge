import Proofs.char_p_root_avoidance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.LT.A filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A Complex IsLocalRing Filter
open frobenius_lift_framework (graded_structure)
open differential_order (prod_pow_units diagonal_torus_element_root_group_frobenius)
open matrix_degree_bounded (le_pow_base_bound transpose_2 multiplier_structure)
variable {n l p : ℕ}

def e2_matrix_product (H : graded_structure n l) (ν : Fin n → Fin l → ℤ) (t : Fin n × Fin n × Finset (Fin n) × (Fin n → ℤˣ)) : Fin l → ℤ :=
  (2 : ℤ) • (H.wt t.1 - H.wt t.2.1) - ∑ o ∈ t.2.2.1, ((1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o) • H.wt o
def multiplicative_submultiplicative (e : Loc p) (H : graded_structure n l) (k : Fin n) (ν : Fin l → ℤ) (u : Fin l → e.Wˣ) : Prop :=
  (∀ v, e.sigma_on_W (prod_pow_units u v) = (prod_pow_units u (v - (v ⬝ᵥ ν) • H.wt k)).1) ∧ (∀ a b, H.wt a ≠ H.wt b → IsUnit ((prod_pow_units u (H.wt a)).1 - prod_pow_units u (H.wt b))) ∧
    IsUnit ((prod_pow_units u (H.wt k)).1 ^ (2 * (p - 1)) - 1)
theorem inst_mem_setOf (w : loc_global_hypotheses) (e : Loc p) {H : graded_structure n l} {s op m ν h k ν₁} (r : paired_weight_structure H s op m ν h) (hk : k ∈ s) (not_dvd_eight : 8 < p)
    (g : ∀ t, e2_matrix_product H ν t ≠ 0 → (2 : ResidueField e.W) ^ (e2_matrix_product H ν t ⬝ᵥ ν₁) ≠ 1) {u : Fin l → e.Wˣ} {ζ : Fin n → e.Wˣ} {h_q : e.Wˣ} {ε : Fin n → ℤˣ}
    (u1 : ∀ k, e.sigma_on_W (u k) = u k) (double_submodule_via_product : ∀ v, residue e.W (prod_pow_units u v) = 2 ^ (v ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (H.wt o ⬝ᵥ ν₁) • ν o)))
    (triple_product_of_t_minus_one_is_zero : prod_pow_units u (H.wt k) = 1) (z0 : ∀ j : ℤ, ¬ (p + 1 : ℤ) ∣ j → IsUnit ((h_q ^ j).1 - 1))
    (integer_matrix_one : ∀ o ∈ s, o ≠ k → residue e.W (ζ o) = (2 ^ (H.wt o ⬝ᵥ ν₁)) ^ (ε o : ℤ) ∧ e.sigma_on_W (ζ o) = ζ o)
    (total_scale : residue e.W (ζ k) = residue e.W h_q ^ (ε k : ℤ) ∧ e.sigma_on_W (ζ k) = (ζ k)⁻¹.1) : multiplicative_submultiplicative e H k (ν k) (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) := by
  classical
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using char_p_nonzero_int_mod_p e.v.hp.1 (prime_maps_to_zero_residue w e) two_ne_zero (by simpa using not_dvd_eight.trans' (by norm_num))
  have c := r.matrix_block_embedding k (r.scaling_factor_existence k hk)
  have L : ∀ v, prod_pow_units (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) v = prod_pow_units u v * ∏ o ∈ s, ζ o ^ (v ⬝ᵥ ν o) := fun v => by rw [differential_order.prod_pow_units_mul, character_product_evaluation_formula]
  generalize (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u' at *
  have germ_data_structure : prod_pow_units u' (H.wt k) = ζ k ^ (2 : ℤ) := by
    rw [L, triple_product_of_t_minus_one_is_zero, one_mul, Finset.prod_eq_single_of_mem k hk fun o a b => by rw [r.dot_product hk a b.symm, zpow_zero], c.two]
  have zp : ∀ {F : Type} [CommRing F] (φ : e.W →+* F) (a : e.Wˣ) (j : ℤ), φ (a ^ j).1 = (Units.map (φ : e.W →* F) a ^ j).1 := fun φ a j => by
    rw [← map_zpow]; rfl
  have int_to_real_matrix_map : ∀ (a : e.Wˣ) (j : ℤ), residue e.W (a ^ j).1 = residue e.W a ^ j := fun a j => (zp _ a j).trans (Units.val_zpow_eq_zpow_val _ _)
  have S1 : ∀ v, e.sigma_on_W (prod_pow_units u' v) = (prod_pow_units u' v * ζ k ^ (2 * -(v ⬝ᵥ ν k))).1 := fun v => by
    rw [L, ← Finset.mul_prod_erase s _ hk, mul_assoc, mul_right_comm, ← _root_.zpow_add]
    simp only [Units.val_mul, map_mul, fixed_by_ring_hom u1, Units.coe_prod, map_prod, zp]
    congr 2
    · rw [show Units.map (e.sigma_on_W : e.W →* e.W) (ζ k) = (ζ k)⁻¹ from Units.ext total_scale.2, _root_.inv_zpow']; congr 2; ring
    · exact Finset.prod_congr rfl fun o a => by
        rw [show Units.map (e.sigma_on_W : e.W →* e.W) (ζ o) = ζ o from Units.ext (integer_matrix_one o (Finset.mem_erase.1 a).2 (Finset.mem_erase.1 a).1).2]
  have nz : ∀ j : ℤ, residue e.W (ζ k ^ j).1 = 1 → (p + 1 : ℤ) ∣ j := fun j a => by_contra fun b =>
    ((z0 _ (mt (ε k).dvd_mul_left.1 b)).map (residue e.W)).ne_zero (by rw [map_sub, map_one, int_to_real_matrix_map, _root_.zpow_mul, ← total_scale.1, ← int_to_real_matrix_map, a, sub_self])
  refine ⟨fun v => ?_, fun a b ne => (residue_ne_zero_iff_isUnit _).1 fun z => ?_, (residue_ne_zero_iff_isUnit _).1 fun z => ?_⟩
  · rw [S1, _root_.zpow_mul, ← germ_data_structure, sub_eq_add_neg, ← neg_smul, differential_order.prod_pow_units_add]
    simp only [prod_pow_units, ← Finset.prod_zpow, ← _root_.zpow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rw [← sub_add_cancel (H.wt a) (H.wt b), differential_order.prod_pow_units_add, Units.val_mul, ← sub_one_mul, map_mul, map_sub] at z
    replace z := sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right ((Units.isUnit _).map _).ne_zero)
    have z' := residue_preserved_under_galois_restriction w e z
    rw [S1, Units.val_mul, map_mul, z, map_one e.sigma_on_W, map_one, one_mul] at z'
    have kappa_injective : (H.wt a - H.wt b) ⬝ᵥ ν k = 0 := by
      have := Int.eq_zero_of_abs_lt_dvd (nz _ z') (by
        have := c.extract_witness_from_existential_bounded_field_degree_framework a; have := c.extract_witness_from_existential_bounded_field_degree_framework b
        rw [sub_dotProduct, abs_lt]; omega)
      omega
    have span_inclusion : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ), ∏ o ∈ s, (2 : ResidueField e.W) ^ f o = 2 ^ ∑ o ∈ s, f o := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s b ih => rw [Finset.prod_insert b, Finset.sum_insert b, zpow_add₀ two, ih]
    refine g (a, b, s, ε) (fun y => ?_) ?_
    · have y0_in_domain_X : ∀ o ∈ s, (H.wt a - H.wt b) ⬝ᵥ ν o = 0 := fun o t => by
        have := congrArg (· ⬝ᵥ ν o) y
        simp only [e2_matrix_product, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at this
        rw [Finset.sum_eq_single_of_mem o t fun o' a b => by rw [r.dot_product a t b, mul_zero], (r.matrix_block_embedding o (r.scaling_factor_existence o t)).two] at this
        exact (mul_eq_zero.1 (show (ε o : ℤ) * _ = 0 by linarith)).resolve_left (ε o).ne_zero
      rw [e2_matrix_product, Finset.sum_eq_zero fun o t => by rw [y0_in_domain_X o t, mul_zero, zero_smul], sub_zero] at y
      exact ne (sub_eq_zero.1 ((smul_eq_zero.1 y).resolve_left two_ne_zero))
    · rw [L, Units.val_mul, map_mul, double_submodule_via_product, Units.coe_prod, map_prod, Finset.prod_congr rfl (g := fun o =>
        2 ^ (H.wt o ⬝ᵥ ν₁ * ε o * (H.wt a - H.wt b) ⬝ᵥ ν o)) fun o t => (em (o = k)).elim (fun q => by rw [q, kappa_injective]; simp) fun q => by
          rw [int_to_real_matrix_map, (integer_matrix_one o t q).1, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc], span_inclusion, ← zpow_add₀ two, map_one] at z
      rw [← z]
      simp only [e2_matrix_product, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_sub, dotProduct_sum, dotProduct_smul,
        sub_add, ← Finset.sum_sub_distrib]
      congr 2
      exact Finset.sum_congr rfl fun o _ => by ring
  · rw [germ_data_structure, map_sub, map_one, sub_eq_zero, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← _root_.zpow_mul] at z
    have := Int.le_of_dvd (by omega) (dvd_sub (dvd_mul_left (p + 1 : ℤ) 4) (nz _ z))
    omega

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p}
theorem frobenius_commutes_with_construction {n l} (H : graded_structure n l) (u : Fin l → e.Wˣ) : matrix_to_complex e (diagonal_torus_element_root_group_frobenius H u) = diagonal_torus_element_root_group_frobenius H fun k => Units.map (twist_map e.toLoc : e.W →* ℂ) (u k) := commutes_with_ring_hom_valuation_embedding_lifting_3 H (twist_map e.toLoc) u
variable (e) in
def seminorm_structure : Prop := ∀ ν (z : e.Wˣ) (k : ℕ), e.sigma_on_W z = z → ∃ (θ : sq_matrix D.n ℚ) (u : Fin e.l₀ → e.Wˣ), matroid_structure_entropy_decomposition_determinant_4 D p θ ∧
  transpose_2 θ D.y₀ = D.y₀ ∧ le_pow_base_bound θ * e.P₀ = e.P₀ * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u) ∧ (∀ k, e.sigma_on_W (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (prod_pow_units u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : fixed_weight_structure) V, joint_eigenvector e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → prod_pow_units u w = 1)
variable {s op m ν h k T} (t : good_tuple_structure_polynomial_representation_and_determinant_solvers e) (r : paired_weight_structure e.H₀ s op m ν h) (galois_span : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, respects_quadratic_scaling e.P₀ σ a k) (global_lift_condition : k ∈ s)
  (hT : cons_bit T = Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ prime_bound o ∨ v = e.P₀ *ᵥ prime_bound (op o)})
include t r galois_span global_lift_condition
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.one_point_case_split_teichmuller_lift_aggregation (option_degree_weight : local_field_conditions) (not_dvd_eight : 8 < p) (hm : ∀ o ∈ s, (m o).natAbs < p) (τ : Fin D.n → e.Wˣ) (η : Fin D.n → ℤˣ)
    (ht : ∀ o ∈ s, e.sigma_on_W (τ o) = (τ o ^ (η o : ℤ)).1 ∧ residue e.W (τ o) ^ 4 ≠ 1)
    (ap : ∀ (J : Set (Fin D.n)) (x : vec_2 D.n e.W) (k : ℕ),
      (∀ (σ : fixed_weight_structure) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.sigma_on_W (x i) = x i ∧ (i ∉ J → x i = 0)) →
      ∃ (a : vec_2 D.n ℚ) (x' : vec_2 D.n e.W), unit_conjugate (int_to_rat_coe a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
        ∀ i, e.sigma_on_W (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i) :
    ∃ y ∈ D.X, ∃ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, respects_quadratic_scaling e.P₀ σ a k ∧ e.H₀.wt a = v}, ∃ (ζ : Fin D.n → e.Wˣ) (ε : Fin D.n → ℤˣ),
      unit_conjugate y = e.P₀ *ᵥ g *ᵥ e.P₀⁻¹ *ᵥ unit_conjugate D.y₀ ∧
      unit_conjugate y - unit_conjugate D.y₀ ∈ Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ prime_bound o ∨ v = e.P₀ *ᵥ prime_bound (op o)} ∧
      (∀ o ∈ s, residue e.W (ζ o) = residue e.W (τ o) ^ (ε o : ℤ) ∧ e.sigma_on_W (ζ o) = (ζ o ^ (η o : ℤ)).1) ∧ ∀ σ : fixed_weight_structure, ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ,
        S σ ((e.P₀ * g) *ᵥ h o) = ((ε : ℤ) : ℂ) • (e.P₀ * g) *ᵥ h o' ∧ σ (twist_map e.toLoc (ζ o)) = twist_map e.toLoc (ζ o') ^ (ε : ℤ) := by
  classical
  have d := t.d
  have f := r.scaling_factor_existence k global_lift_condition
  have valuation_prime_not_dvd : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → ∃ b : e.W, z * b = 1 ∧ e.sigma_on_W b = b := fun z a b => by
    have u := (residue_ne_zero_iff_isUnit (z : e.W)).1 (map_intCast (residue e.W) z ▸ char_p_nonzero_int_mod_p e.v.hp.1 (prime_maps_to_zero_residue t.w e.toLoc) a b)
    exact u.exists_right_inv.imp fun c q => ⟨q, u.mul_left_cancel (by rw [q, ← map_intCast e.sigma_on_W, ← map_mul, q, map_one])⟩
  obtain ⟨hf, f1, f2⟩ := valuation_prime_not_dvd 2 two_ne_zero (by omega)
  choose! inverse_right_mul_eq_one m1 double_poly_map using fun o u => valuation_prime_not_dvd (m o) (r.matrix_block_embedding o (r.scaling_factor_existence o u)).ne (hm o u)
  choose! indicator_vec d1 d2 using fun o u => cayley_hamilton_generalized t.w e.toLoc option_degree_weight (by omega) (τ o) (η o) (ht o u).1 (ht o u).2
  have ideal_O_mul_vec_closed : ∀ o, e.H₀.wt o ≠ 0 → op (op o) = o := fun o u =>
    (e.H₀.one _ _ (by rw [(r.matrix_block_embedding _ (r.matrix_block_embedding o u).weight_at_j_nonzero).neg_2, (r.matrix_block_embedding o u).neg_2, neg_neg]) u).symm
  have on : ∀ o ∈ s, op o ∉ s := fun o u v => by
    have c := r.matrix_block_embedding o (r.scaling_factor_existence o u)
    have c1 := c.delta_eq_difference
    have c2 := c.two
    have := r.dot_product v u fun q => by rw [q] at c1; omega
    omega
  obtain ⟨a₁, y, one_le_y_x, y2⟩ := ap {a | ∃ σ, respects_quadratic_scaling e.P₀ σ a k} (fun a => if a ∈ s then 1 else if op a ∈ s ∧ e.H₀.wt a ≠ 0 then 2 * indicator_vec (op a) * inverse_right_mul_eq_one (op a) else 0) 1
    (fun σ i j q => ⟨fun ⟨_, u⟩ => ⟨_, d.relation_transitivity_transition_matrix_eigenspace (d.relation_symmetry_transition_matrix_eigenspace q ((d.sj σ).char_zero_cancellation q ((d.sj _).nonzero_weight_reflects_from_H0 u f))) u f⟩, fun ⟨_, u⟩ => ⟨_, d.relation_transitivity_transition_matrix_eigenspace q u f⟩⟩) fun i =>
      ⟨by split_ifs with a b; exacts [map_one _, by rw [map_mul, map_mul, d1 _ b.1, double_poly_map _ b.1, map_ofNat], map_zero _], fun q => by
        rw [if_neg fun a => q ((galois_span i).1 ⟨i, a, .inl rfl⟩), if_neg fun a => q ((galois_span i).1 ⟨_, a.1, .inr (ideal_O_mul_vec_closed i a.2).symm⟩)]⟩
  have submonoid_element_is_nonsingular : integral_matrix_structure e.P₀ fun i => twist_map e.toLoc (y i) := by have := d.rational_matrix_to_real_group a₁; rwa [one_le_y_x, d.tower_10_pow_100] at this
  obtain ⟨a₀, m₀, n₀⟩ := d.nonvanishing_evaluation_existence
  have fiber_norm_scaling := d.Z_satisfies_relation r m₀ (fun o u => n₀ o (r.scaling_factor_existence o u)) submonoid_element_is_nonsingular
  have c₀ := d.action_preserves_C (M.maps_into (coe_mem_real_span m₀))
  have r₀ := d.rational_matrix_to_real_group a₀
  choose! ceil_t_pow psi_alpha matrix_right_inverse matrix_left_inverse using fun o u => bounded_factorial_instance t.w e.toLoc (c := property_z_monotone_in_R e.H₀ o (e.P₀⁻¹ *ᵥ unit_conjugate (int_to_rat_coe a₀))) (by
    rw [algebraMap_id, ad, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (matrix_vector_product_entries_in_subring (t.matrix_eq_entrywise (A := e.K) fun w => w.1.2).2 (fun j => LT.embedding_equals_composition_map a₀ ▸ SubfieldClass.ratCast_mem e.K (a₀ j)) i)
      (intCast_mem _ _)) (n₀ o (r.scaling_factor_existence o u)) (d.evaluation_equivariance_under_constraint r₀ c₀ (d.constraint_set_reflexive_at_fixed_point t.reindexed_product_function.1))
  generalize e.P₀⁻¹ *ᵥ unit_conjugate (int_to_rat_coe a₀) = x₀ at *
  obtain ⟨N, ⟨y₁, Y_main, z, integer_matrix_one, total_scale⟩, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt))).eventually fiber_norm_scaling).and
      (eventually_all.2 fun o => eventually_gt_atTop (ceil_t_pow o).toNat)).exists
  have sum_of_coefficients : (p : ℂ) ^ N ≠ 0 := pow_ne_zero _ (zeta_eval_pair e.toLoc)
  push_cast at integer_matrix_one total_scale
  have hx : ∀ o ∈ s, twist_map e.toLoc (p * (psi_alpha o * p ^ (N - ceil_t_pow o - 1).toNat)) = p ^ N * property_z_monotone_in_R e.H₀ o x₀ := fun o u => by
    have := hN o
    rw [matrix_left_inverse o u, map_mul, map_mul, map_pow, map_natCast, mul_left_comm, mul_left_comm (_ ^ N), ← pow_succ', ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ (zeta_eval_pair e.toLoc)]
    congr 2; omega
  have l_fixes_vector_c : twist_map e.toLoc hf = 2⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [map_ofNat] using congrArg (twist_map e.toLoc) f1)
  have power_p_minus_one_in_closure : ∀ o ∈ s, (p ^ N * z o) ^ 2 = (p ^ N * property_z_monotone_in_R e.H₀ o x₀) ^ 2 + m o / 2 * twist_map e.toLoc (y o) * twist_map e.toLoc (y (op o)) := fun o u => by
    rw [mul_pow, integer_matrix_one o u, inv_pow]; field_simp
  choose! Z ζ ε e1 e2 g_inverse_lipschitz using fun o u => d2 o u ((p * (psi_alpha o * p ^ (N - ceil_t_pow o - 1).toNat)) ^ 2 + m o * hf * y o * y (op o)) (p ^ N * z o)
    (by simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, matrix_right_inverse o u, f2, (y2 _).1]) (by
      have q_bracket_bound := (residue_eq_iff_congruent_mod_p t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 o).2.2)
      have pm_identity := (residue_eq_iff_congruent_mod_p t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 (op o)).2.2)
      rw [if_pos u] at q_bracket_bound
      rw [if_neg (on o u), ideal_O_mul_vec_closed o (r.scaling_factor_existence o u), if_pos ⟨u, (r.matrix_block_embedding o (r.scaling_factor_existence o u)).weight_at_j_nonzero⟩] at pm_identity
      rw [map_add, map_pow, map_mul, map_natCast, prime_maps_to_zero_residue t.w, zero_mul, zero_pow two_ne_zero, zero_add, map_mul, map_mul, q_bracket_bound, pm_identity, ← map_mul, ← map_mul]
      exact congrArg _ (by push_cast at f1; linear_combination (m o * inverse_right_mul_eq_one o * indicator_vec o) * f1 + indicator_vec o * m1 o u))
    (by rw [power_p_minus_one_in_closure o u, map_add, map_pow, hx o u, map_mul, map_mul, map_mul, l_fixes_vector_c, map_intCast, div_eq_mul_inv])
  have z0 : ∀ o ∈ s, (p : ℂ) ^ N * z o ≠ 0 := fun o u => e1 o u ▸ ((Z o).isUnit.map _).ne_zero
  obtain ⟨g, g1, g2⟩ := r.compose_power_map (A := e.w.V.toSubring) (Ψ := {v | ∃ a σ, respects_quadratic_scaling e.P₀ σ a k ∧ e.H₀.wt a = v}) (fun o => p ^ N * property_z_monotone_in_R e.H₀ o x₀)
    (fun i => twist_map e.toLoc (y i)) (fun o => p ^ N * z o) fun o u => by
      obtain ⟨b, hb⟩ := (residue_ne_zero_iff_isUnit (Z o + p * (psi_alpha o * p ^ (N - ceil_t_pow o - 1).toNat) : e.W)).1 (by
        simp [prime_maps_to_zero_residue t.w, ((Z o).isUnit.map (residue e.W)).ne_zero])
      have q := congrArg (twist_map e.toLoc) hb
      rw [map_add, hx o u, e1 o u] at q
      refine ⟨⟨_, ((galois_span _).1 ⟨o, u, .inl rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, ⟨_, ((galois_span _).1 ⟨o, u, .inr rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, z0 o u,
        q ▸ (b.isUnit.map _).ne_zero, power_p_minus_one_in_closure o u, ?_, ?_⟩
      · simpa [← e1 o u, l_fixes_vector_c, div_eq_mul_inv] using embedding_image_in_valuation_ring e.toLoc (-y o * ((Z o)⁻¹.1 * hf))
      · simpa [← q, div_eq_mul_inv] using embedding_image_in_valuation_ring e.toLoc (y (op o) * b⁻¹.1)
  refine ⟨y₁, Y_main, g, g1, ζ, ε, ?_, ?_, g_inverse_lipschitz, fun σ o u => ?_⟩
  · rw [total_scale, g2 _ (d.action_preserves_C (M.maps_into e.tower_one_lower_bound.1.2.2))]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun o u => ?_))
    have := right_ne_zero_of_mul (z0 o u)
    rw [inv_pow]
    match_scalars <;> field_simp
  · simp only [total_scale, mulVec_add, d.int_to_real_add_hom, add_sub_cancel_left, mulVec_sum, mulVec_smul, mulVec_sub]
    exact sum_mem fun o u => Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inl rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inl rfl)⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inr rfl)⟩)))) (Submodule.subset_span ⟨o, u, .inl rfl⟩))
  have transformed_cubic : ∀ o ∈ s, (e.P₀ * g) *ᵥ h o = (p ^ N * z o)⁻¹ • ((p : ℂ) ^ N • e.P₀ *ᵥ (property_z_monotone_in_R e.H₀ o x₀ • h o) +
      e.P₀ *ᵥ (twist_map e.toLoc (y o) • prime_bound o + twist_map e.toLoc (y (op o)) • prime_bound (op o))) := fun o u => by
    rw [← mulVec_mulVec, g2 _ (r.co o).1, Finset.sum_eq_single_of_mem o u fun o' a b => by rw [(r.co o).2, r.dot_product a u b]; simp, (r.co o).2,
      (r.matrix_block_embedding o (r.scaling_factor_existence o u)).two, ← mulVec_smul, ← mulVec_add, ← mulVec_smul]
    exact congrArg _ (by module)
  obtain ⟨o₁, q⟩ := d.exists_equivalence_x σ o
  obtain ⟨_, q'⟩ := (galois_span o).1 ⟨o, u, .inl rfl⟩
  obtain ⟨o', u', pm_identity⟩ := (galois_span o₁).2 ⟨_, d.relation_transitivity_transition_matrix_eigenspace q q' f⟩
  obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := d.orbit_invariant_relations r r₀ c₀ submonoid_element_is_nonsingular u u' (pm_identity.imp (· ▸ q) (· ▸ q))
  refine ⟨o', u', ?_⟩
  rw [transformed_cubic o u, transformed_cubic o' u', e2 o u, e2 o' u', s_smul_compat, map_add, s_smul_compat, t1, t2, map_inv₀, map_div₀, map_add, map_sub, map_one, map_pow, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show σ (p ^ N * z o) ^ 2 = (p ^ N * z o') ^ 2 by
    rw [← map_pow, power_p_minus_one_in_closure o u, power_p_minus_one_in_closure o' u', map_add, opaque_implication_3, map_pow, map_mul, mul_pow, sum_bounded_by_next_growth, map_pow, map_natCast, mul_pow]) with q | q
  · exact ⟨1, by simp [q]⟩
  · exact ⟨-1, by simp [q, inv_neg, sub_eq_add_neg]⟩
include hT
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.coefficient_true_branch (fiber_norm_scaling : seminorm_structure e) {w_measure} (z : ∀ a σ, respects_quadratic_scaling e.P₀ σ a k → e.H₀.wt a ⬝ᵥ w_measure = 0) {b : e.Wˣ} (c : e.sigma_on_W b = b) : ∃ (θ : sq_matrix D.n ℚ) (u : Fin e.l₀ → e.Wˣ),
    matroid_structure_entropy_decomposition_determinant_4 D p θ ∧ le_pow_base_bound θ * e.P₀ = e.P₀ * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u) ∧ (∀ k, e.sigma_on_W (u k) = u k) ∧ (∀ w, (p : e.W) ∣ (prod_pow_units u w).1 - (b ^ (w ⬝ᵥ w_measure)).1) ∧
      prod_pow_units u (e.H₀.wt k) = 1 ∧ (∀ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, respects_quadratic_scaling e.P₀ σ a k ∧ e.H₀.wt a = v}, Commute (matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u)) g) ∧
      (∀ x ∈ D.shifted_set T D.y₀, matrix_degree_bounded.transpose_2 θ x = x) ∧ ∀ α, matrix_degree_bounded.structure_equivalence_section_bundle_quotient D e.r 3 T α → Commute α θ := by
  obtain ⟨θ, u, a1, -, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := fiber_norm_scaling w_measure b 1 c
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := t.d.coefficient_true_branch r galois_span (r.scaling_factor_existence k global_lift_condition) hT (a2.trans (congrArg _ (frobenius_commutes_with_construction _ _))) z fun w q =>
    Units.ext ((commutes_with_ring_hom_valuation_embedding_lifting_2 _ _ _).symm.trans (by rw [(a_le_t_minus_invR_times_J_with_Q w).2 q]; exact map_one _))
  exact ⟨θ, u, a1, a2, a3, fun w => pow_one (p : e.W) ▸ (a_le_t_minus_invR_times_J_with_Q w).1, Units.ext (twist_map_injective e.toLoc ((commutes_with_ring_hom_valuation_embedding_lifting_2 _ _ _).trans (by rw [bound_iterated]; simp))),
    fun g q => frobenius_commutes_with_construction e.H₀ u ▸ k_leq_R_bound g (upper_monotone_in_level (fun i a b _ _ => root_elem_in_unipotent a b (Subring.mem_top _)) q), card_le_two_pow_T, block_matrix_assembly _ _⟩
omit t r galois_span global_lift_condition hT
theorem main_result_valuation_embedding_lifting (w : loc_global_hypotheses) (option_degree_weight : local_field_conditions) (ap : heat_kernel_expansion) (conditional_select : galois_fixed_matrix_factorization) (fiber_norm_scaling : m_def_14) (property_embedding_monotone_in_R : consequences) (rk : invariant_subspace_existence) : global_element_property := fun D C g ite_choice => by
  classical
  have d := all_data_admit_good_polynomial_valuation_embedding_lifting_3 D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.sub_module_action_property f
  choose h hh using fun o => weight_condition_existence d.σ (ν o)
  obtain ⟨c₁, h₁⟩ := relation_B_unique option_degree_weight (fun (J : Finset _) π => local_chart_structure_nonvanishing_interpolation g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ prime_bound i = if i ∈ J then prime_bound i else 0)
    (fun J π π' a b => sub_eq_zero.1 (local_chart_structure_nonvanishing_interpolation.cons_zero_extend g.hH.1 (fun y => (a.1 y).sub_left (b.1 y)) fun i f => by rw [sub_mulVec, a.2 i f, b.2 i f, sub_self]))
    fun J π σ a => ⟨a.1.map σ, fun i f => by
      have : S σ (prime_bound i) = prime_bound i := funext fun j => show σ (prime_bound i j) = _ by by_cases e : j = i <;> simp [e]
      rw [← this, ← s_matrix_compat, a.2 i f, apply_ite (S σ), map_zero]⟩
  obtain ⟨c₂, -, h₂⟩ := ap D C g ite_choice
  obtain ⟨c₃, -, h₃⟩ := fiber_norm_scaling D C g ite_choice
  obtain ⟨ν₁, c₄, h₄⟩ := pair_representation_set (e2_matrix_product g.H₀ ν)
  obtain ⟨h_witness_32, -, h₅, -⟩ := d.σ.H_satisfies_conditions
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_witness_32 + 8, by omega, fun p _ e u l F etale_and_subring i f theta_specialization => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : seminorm_structure e := h₃ p e u (by omega)
  subst u
  have t : good_tuple_structure_polynomial_representation_and_determinant_solvers e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (prime_maps_to_zero_residue w e.toLoc)
  have fr := (frame_iff_frame_at_point (s := e.toapprox_condition_A)).1 etale_and_subring.fr.1
  have q := d.frame_implies_compatibility fr etale_and_subring.fr.2.2
  obtain ⟨V, index_map_apply⟩ := q.index_map_apply
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.char_zero_cancellation a₀ f
  obtain ⟨s, r, global_lift_condition, galois_span⟩ := d.jet_universe_contains_special_set (fun o f => (property_embedding_monotone_in_R D _ _ _ _ ite_choice d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, implies_E⟩, W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := property_embedding_monotone_in_R D _ _ _ _ ite_choice d k f₀
  obtain ⟨k₁, r₁⟩ := d.exists_equivalence_x σ₁ k
  have f₁ := (d.sj σ₁).nonzero_weight_reflects_from_H0 r₁ f₀
  obtain ⟨T, bilinear_rank, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => implies_E (by rw [d.nonzero_entry_gives_eigenvector_relation r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (galois_span a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.relation_transitivity_transition_matrix_eigenspace u (d.relation_symmetry_transition_matrix_eigenspace r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.relation_transitivity_transition_matrix_eigenspace u r₁ f₀⟩⟩
  obtain ⟨π, cd, h_valuation_lt_one, h_pi_prop, h_frob_complement⟩ := existence_of_commuting_projection (determinant_nat_abs e.hH.1) (W := W.map (matrix_to_complex e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.surjectivity_alpha x
    exact ⟨_, w_of_EE_identity x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ prime_bound j = prime_bound j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := h_pi_prop _ (h_valuation_lt_one (prime_bound j))
    conv_lhs at b => rw [cd.vec_single_of_vanishing e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.vec_single_of_vanishing e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have perm_cond_apply : ∀ j a, twist_map e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (twist_map e.toLoc) *ᵥ prime_bound j) a := fun j a => by simp
  have A_factorial_bound : idempotent_projection_properties e.H π i := ⟨matrix_map_injective ((transform_mul_action _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (h_pi_prop _ (h_valuation_lt_one x)))),
    fun y => matrix_map_injective (by
      rw [transform_mul_action, transform_mul_action, show matrix_to_complex e (ad e.H.L e.W y) = ad e.H.L ℂ (twist_map e.toLoc ∘ y) from Matrix.ext fun a b =>
        show twist_map e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => twist_map_injective e.toLoc (by
        rw [perm_cond_apply, h_pi_prop _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, w_of_WEx_identity, (mulVec_mulVec _ _ _).trans (q.vec_single_of_vanishing a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨h_q, integer_matrix_one, total_scale⟩ := (option_degree_weight.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, iterated_power_tower_bounded_height_finiteness⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using char_p_nonzero_int_mod_p e.v.hp.1 (prime_maps_to_zero_residue w e.toLoc) two_ne_zero (by omega))
  have int_to_real_matrix_map : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.sigma_on_W (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← iterated_power_tower_bounded_height_finiteness]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.sigma_on_W : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [iterated_power_tower_bounded_height_finiteness, map_ofNat]))))⟩
  obtain ⟨y, Y_main, g, g1, ζ, ε, one_le_y_x, y2, e1, e2⟩ := t.one_point_case_split_teichmuller_lift_aggregation r galois_span global_lift_condition option_degree_weight (by omega) (fun o u => (h₅ (r.matrix_block_embedding o (r.scaling_factor_existence o u))).trans_lt (by omega))
    (fun o => if o = k then h_q else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using integer_matrix_one, fun z => ((total_scale 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : e2_matrix_product e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [e2_matrix_product, (r.matrix_block_embedding o (r.scaling_factor_existence o u)).neg_2, Finset.sum_empty]; module
      exact ⟨by simpa using (int_to_real_matrix_map _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.scaling_factor_existence o u)) (by
        rw [← z, (int_to_real_matrix_map _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, -⟩ := t.coefficient_true_branch r galois_span global_lift_condition hT nm (w_measure := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (galois_span a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.dot_product v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.matrix_block_embedding o (r.scaling_factor_existence o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.matrix_block_embedding o (r.scaling_factor_existence o v)).neg_2, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [iterated_power_tower_bounded_height_finiteness, map_ofNat])
  obtain ⟨s1, s2, cancellation_mod_three⟩ := inst_mem_setOf w e.toLoc r global_lift_condition (by omega) h₄ (ε := ε) (ζ := ζ) k_leq_R_bound (fun v => ((residue_eq_iff_congruent_mod_p w e.toLoc).2 (card_le_two_pow_T v)).trans (int_to_real_matrix_map _).1) block_matrix_assembly total_scale
    (fun o u b => by simpa [b, (int_to_real_matrix_map _).1] using e1 o u) (by simpa using e1 k global_lift_condition)
  have γ := (H_satisfies_conditions d.σ).1
  obtain ⟨g', g2, gg⟩ := differential_order.U_has_inverses γ.tohypothesis_structure_nonzero_weights g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, respects_quadratic_scaling e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    upper_monotone_in_level fun i a _ _ c => root_elem_in_group_G a (AddSubgroup.mem_top _) c
  have lm := d.homogenize_with_none.mul (bilinear_intertwine_iff_adjoint.2 (γ.G_is_in_domain (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := differential_order.product_of_inverses d.r gg
  have h_idempotent_5 := mul_eq_one_comm.1 pp
  have submonoid_element_is_nonsingular := fun σ => proportional_entries_from r lm pp (fun o => Units.map (twist_map e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [frobenius_commutes_with_construction, diagonal_torus_element_root_group_frobenius]; simp only [map_prod, map_zpow, character_product_evaluation_formula]] at submonoid_element_is_nonsingular
  have ra' : ∀ σ : fixed_weight_structure, (e.P₀ * g * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← differential_order.diagonal_mul_2, transform_mul_action, ← mul_assoc (_ * g), mul_assoc _ g, ← (le_two_pow_T g g1).eq, ← mul_assoc e.P₀, ← bound_iterated, mul_assoc (le_pow_base_bound θ₁), mul_assoc (le_pow_base_bound θ₁),
      mul_assoc (le_pow_base_bound θ₁), Matrix.map_mul, submonoid_element_is_nonsingular, show (le_pow_base_bound θ₁).map σ = le_pow_base_bound θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.matrix_eq_entrywise (A := e.w.V.toSubring) (embedding_image_in_valuation_ring e.toLoc)
  have inv_gamma_mul_eq_one : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (iterated_power_tower_bounded_height_finiteness ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    matrix_mul_subring (matrix_mul_subring (matrix_mul_subring c.1 (G_entries_in_A inv_gamma_mul_eq_one (le g1))) fun _ _ => embedding_image_in_valuation_ring e.toLoc _) (matrix_mul_subring (G_entries_in_A inv_gamma_mul_eq_one (le g2)) c.2)
  obtain ⟨θ', t1, t2, sum_bounded_by_next_growth⟩ := conditional_select D p e.w _ _ y Y_main e.v.hp.1 (bilinear_intertwine_iff_adjoint.1 ((lm.mul (bilinear_intertwine_iff_adjoint.2 (frobenius_commutes_with_construction e.H₀ u ▸ differential_order.diagonal_is_weyl_group_element _))).mul (lm.action_preserves_membership pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_idempotent_5, one_mul, ← mul_assoc (matrix_to_complex e _), ← transform_mul_action, differential_order.diagonal_inv,
      show matrix_to_complex e (1 : sq_matrix D.n e.W) = 1 from map_one (twist_map e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [one_le_y_x, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), h_idempotent_5, one_mulVec, ← mulVec_mulVec, frobenius_commutes_with_construction,
      unit_action_trivial_on_fixed_points (d.action_preserves_C (M.maps_into e.tower_one_lower_bound.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := q.weighted_product_sum (upper_monotone_in_level (fun i a b _ _ => root_elem_in_unipotent a b (Subring.mem_top _)) g2)
  have integer_null_vector_existence_result : g₀ * matrix_to_complex e F = matrix_to_complex e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, analytic_zeta_polynomial_dependence_result, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have trace_sequence : ∀ u, matrix_to_complex e F * e.P₀ * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u) = matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H fun k => prod_pow_units u (V k)) * (matrix_to_complex e F * e.P₀) := fun u => by
    rw [frobenius_commutes_with_construction, frobenius_commutes_with_construction, index_map_apply.diagonal_torus_element_root_group_frobenius]
    exact congrArg (diagonal_torus_element_root_group_frobenius e.H · * _) (funext fun k => Units.ext (commutes_with_ring_hom_valuation_embedding_lifting_2 _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.sub_module_action_property f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 submonoid_element_is_nonsingular ra' en c bound_iterated k_leq_R_bound card_le_two_pow_T block_matrix_assembly le_two_pow_T int_to_real_matrix_map hc hh
  refine ⟨T, θ', fun j => (prod_pow_units u (e.H.wt j ᵥ* V)).1, π, y, ⟨Y_main, toR_mem_span_toR.2 fun φ => ?_⟩, g₀, eta2_over_eta3_cubed, bilinear_rank, A_factorial_bound, ⟨t2, sum_bounded_by_next_growth, frame_iff_frame_at_point.2 (fr.matrix_conjugate ((H_satisfies_conditions e.hH.1).1.G_is_in_domain eta2_over_eta3_cubed)
    (bilinear_intertwine_iff_adjoint.1 (lm.mul (d.homogenize_with_none.action_preserves_membership d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.p_lifts_to_ring, one_mul, pp]) (by simp only [one_le_y_x, ← mulVec_mulVec]) integer_null_vector_existence_result), ?_,
      fun a b ne => ?_, fun a z => by simp [z, differential_order.prod_pow_units_at_zero_equals_one], fun a => ?_⟩, ⟨i, A_factorial_bound, by simpa only [← index_map_apply i k a₀] using cancellation_mod_three⟩, fun ν₂ b proj_second_component block_extract_lower_right => ?_⟩
  · convert lie_algebra_galois_descent.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [unit_conjugate]
  · rw [integer_null_vector_existence_result, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_idempotent_5, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_sequence]
    simp only [diagonal_torus_element_root_group_frobenius, unit_product_matrix_commute, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', c0_prime_bound⟩ := q.row b
    simpa only [← index_map_apply _ _ x1, ← index_map_apply _ _ c0_prime_bound] using s2 a' b' fun z => ne (q.weight_preservation_under_Q x1 c0_prime_bound z)
  · obtain ⟨b, x1⟩ := e.hH.1.std_transform_preserves_range ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, reflection_map_apply_x, sub_vecMul, smul_vecMul, ← index_map_apply i k a₀, ← dotProduct_mulVec, q.block_to_move_alt index_map_apply a₀ ci (r.matrix_block_embedding k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, reduce_dot_product, theta_specialization, mul_zero, sub_zero]
  obtain ⟨w_measure, rfl, x1, -⟩ := q.lift index_map_apply ν₂
  obtain ⟨θ, v, v1, v2, v3, bound_g_by_beta_J, -, height_one_spectrum_at_five, v6, colon_bound_2⟩ := t.coefficient_true_branch r galois_span global_lift_condition hT nm (w_measure := w_measure) (fun a σ u => by
    have x0 := (index_map_apply.dot_product a₀ w_measure).trans proj_second_component.1
    rcases W_cubed_zero σ with ⟨o, z, c0_prime_bound, n0_times_c0_cubed_bound⟩ | c0_prime_bound
    · obtain rfl := d.relation_index_uniqueness u (d.v_implies_w_condition n0_times_c0_cubed_bound) f₀
      exact c0_prime_bound.elim (fun c0_prime_bound => c0_prime_bound ▸ x0) fun c0_prime_bound => by rw [differential_order.weight_dot_product_negation c0_prime_bound, x0, neg_zero]
    by_cases! o : ∃ j, (matrix_to_complex e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (index_map_apply.dot_product o w_measure).trans (proj_second_component.2 j (funext fun b => twist_map_injective e.toLoc ((perm_cond_apply j b).trans ((congrFun (h_frob_complement _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, n0_times_c0_cubed_bound, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ prime_bound k)) z
      rw [c0_prime_bound z n0_times_c0_cubed_bound, mulVec_zero, d.nonzero_entry_gives_eigenvector_relation u f₀, mulVec_smul, mulVec_mulVec, q.vec_single_of_vanishing o (q.nonzero_weight_reflects_from_H0 o ((d.sj σ).nonzero_weight_reflects_from_H0 u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) block_extract_lower_right
  refine ⟨θ, _, poly_size_bound (u := fun k => prod_pow_units v (V k)) fun k => fixed_by_ring_hom v3 _, v1, ?_, fun a a' => ?_, map_q_matrix_injective ?_, v6, colon_bound_2⟩
  · rw [← Matrix.mul_one (_ * le_pow_base_bound θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (le_pow_base_bound θ), v2, ← Matrix.mul_assoc, trace_sequence, transform_mul_action, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [diagonal_torus_element_root_group_frobenius, graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [unit_product_matrix_commute, dotProduct_mulVec]; exact bound_g_by_beta_J _, dvd_zero _]
  · have c0_prime_bound : le_pow_base_bound θ = e.P₀ * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have n0_times_c0_cubed_bound : Commute (matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ v)) (matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← transform_mul_action, ← transform_mul_action, differential_order.diagonal_mul_2, differential_order.diagonal_mul_2, mul_comm]
    have delta_le_v0_times_two_pow_T := (((height_one_spectrum_at_five g g1).mul_right n0_times_c0_cubed_bound).mul_right (height_one_spectrum_at_five g' g2)).eq
    rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, t1, c0_prime_bound]
    linear_combination (norm := noncomm_ring) e.P₀ * delta_le_v0_times_two_pow_T * e.P₀⁻¹            + e.P₀ * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ v) * d.p_lifts_to_ring * g * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u) * g' * d.p_lifts_to_ring * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ v) * e.P₀⁻¹

end almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
