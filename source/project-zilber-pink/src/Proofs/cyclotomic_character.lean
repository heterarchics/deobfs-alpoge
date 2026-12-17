import Proofs.valuation_adic_completeness_2
import Proofs.adjoint_trace_form
import Proofs.algebraic_independence_transfer_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework.A
open Matrix Complex PadicInt
open frobenius_lift_framework (rule_entry)
variable {p n : ℕ} [hp : Fact p.Prime]

omit hp in
theorem galois_fixed_by_valuation_approximation (v : rule_entry p) {σ : fixed_weight_structure} (h : ∀ a, v.ν (σ a) = v.ν a) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε) : σ a = a := by
  rw [← sub_eq_zero, ← v.ν.eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (v.ν.nonneg _)
  obtain ⟨q, hq⟩ := ha _ (half_pos e)
  have : σ a - a = σ (a - q) - (a - q) := by simp
  have t := v.ν.sub_le_add (σ (a - q)) (a - q)
  rw [h] at t; rw [this]; linarith
theorem height_range_card (stratified_image_dimension_bound : is_p_adic_int_cond) (u : p_adic_field_data p) (h2 : 2 < p) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, u.v.ν (a - q) < ε) : a ∈ u.j.range :=
  (stratified_image_dimension_bound p u a h2).2 ((stratified_image_dimension_bound p u a h2).1 fun _ s => galois_fixed_by_valuation_approximation u.v s.1 ha) (galois_fixed_by_valuation_approximation u.v (fun a => (u.v.fr a).1) ha)
theorem valuation_implies {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {u : p_adic_field_data p} {w : matrix_degree_bounded.transcendental_witness p} (e : product_dimension_structure u w) {y : vec_2 D.n ℝ} (g : uniform_diophantine_structural_data.good_function_structure_probabilistic_independence_bounds C u.v y) : matrix_degree_bounded.has_good_index w C y := by
  classical
  obtain ⟨hy, ⟨T, hT, pr⟩, -⟩ := g
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y hy)
  haveI : Nonempty (Fin (C.r 3)) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => u.v.ν (C.θ 3 y i)
  have m : 0 < u.v.ν (C.θ 3 y i) := (u.v.ν.pos h₀).trans_le (hi i₀)
  have nm : frobenius_lift_framework.trace_JAJA C u.v y = u.v.ν (C.θ 3 y i) := le_antisymm (ciSup_le hi) (Finite.le_ciSup (fun i => u.v.ν (C.θ 3 y i)) i)
  have le : ∀ j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := fun j => by rw [map_div₀]; exact (div_le_one m).2 (hi j)
  refine ⟨i, hy, u.v.ν.pos_iff.1 m, fun j => (e _).2 (le j), T, hT, fun j hj => le_antisymm
    ((w.V.valuation_le_one_iff _).2 ((e _).2 (le j))) (not_lt.1 fun h => ?_)⟩
  have one : ∏ j ∈ T, u.v.ν (C.θ 3 y j / C.θ 3 y i) = 1 := by
    simp only [map_div₀, Finset.prod_div_distrib, Finset.prod_const]
    rw [← map_prod, pr, nm, div_self (pow_pos m _).ne']
  rw [← Finset.mul_prod_erase T _ hj] at one
  have a : ∏ j ∈ T.erase j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
    (fun _ _ a b => ⟨mul_nonneg a.1 b.1, mul_le_one₀ a.2 b.1 b.2⟩) ⟨zero_le_one, le_rfl⟩ fun j _ => ⟨u.v.ν.nonneg _, le j⟩).2
  have b := (lower_tail_sup e).1 h
  nlinarith [u.v.ν.nonneg (C.θ 3 y j / C.θ 3 y i)]
abbrev Z_F_family (p : ℕ) [Fact p.Prime] : fixed_weight_structure →* ℤ_[p]ˣ := cyclotomicCharacter ℂ p
theorem cyclotomic_character_satisfies_relation (σ : fixed_weight_structure) : acts_as_p_power_frobenius σ (Z_F_family p σ) := fun i ζ h => by
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : ℂ) := fun i => ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)⟩
  rw [cyclotomicCharacter.spec p σ ζ h]
  exact congrArg _ (ZMod.val_cast_of_lt (appr_lt _ _))
theorem zmod2_sign_decomposition_as_binary_convolution {σ : fixed_weight_structure} {z : ℤ_[p]ˣ} (h : acts_as_p_power_frobenius σ z) : z = Z_F_family p σ := Units.ext (ext_of_toZModPow.1 fun i => by
  have r := isPrimitiveRoot_exp (p ^ i) (pow_ne_zero _ hp.out.ne_zero)
  exact congrArg (Nat.cast : ℕ → ZMod (p ^ i)) (r.pow_inj (appr_lt _ _) (appr_lt _ _)
    ((h i _ r.pow_eq_one).symm.trans (cyclotomic_character_satisfies_relation σ i _ r.pow_eq_one))))
def eval2_U_j_scaling (p n : ℕ) [Fact p.Prime] (w : ℤ) (σ : fixed_weight_structure) : sq_matrix n ℤ_[p] := diagonal fun _ => (Z_F_family p σ ^ w).1
theorem integrality_transfer_through_injective_map (u : p_adic_field_data p) {a : ℂ} (h : IsAlgebraic ℚ a) : u.vanishing_ideal_cone_geometry {a} := fun b hb => by
  rw [Finset.mem_singleton.1 hb]; exact h.tower_top u.K
theorem empty_set_diagonal_cyclotomic (u : p_adic_field_data p) (w : ℤ) : u.structure_lt_m ∅ (eval2_U_j_scaling p n w) := by
  refine ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp [eval2_U_j_scaling], fun σ _ τ _ => by
    simp [eval2_U_j_scaling, diagonal_mul_diagonal, mul_zpow], fun ε e => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p e
  have r := isPrimitiveRoot_exp (p ^ (k + 1)) (pow_ne_zero _ hp.out.ne_zero)
  refine ⟨_, integrality_transfer_through_injective_map u ((r.isIntegral (pow_pos hp.out.pos _)).tower_top (A := ℚ)).isAlgebraic, fun σ _ f i i' => ?_⟩
  have a : (Z_F_family p σ).1.appr (k + 1) = 1 := r.pow_inj (appr_lt _ _) (Nat.one_lt_pow k.succ_ne_zero hp.out.one_lt)
    (by rw [← cyclotomic_character_satisfies_relation σ _ _ r.pow_eq_one, f _ (Finset.mem_singleton_self _), pow_one])
  have b : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (Z_F_family p σ) = 1 :=
    Units.ext ((congrArg (Nat.cast : ℕ → ZMod (p ^ (k + 1))) a).trans Nat.cast_one)
  have c₀ : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (Z_F_family p σ ^ w) = 1 := by rw [map_zpow, b, _root_.one_zpow]
  have c : toZModPow (k + 1) (Z_F_family p σ ^ w).1 = 1 := by have := congrArg Units.val c₀; exact this
  have d : (Z_F_family p σ ^ w).1 - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ (k + 1)} := by
    rw [← ker_toZModPow, RingHom.mem_ker, map_sub, c, map_one, sub_self]
  have := (norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ k.le_succ) d)
  rw [Matrix.sub_apply, eval2_U_j_scaling, diagonal_apply, one_apply]
  split_ifs
  · exact this.trans_lt hk
  · simpa using e
theorem wt {S : p_adic_field_data p → (fixed_weight_structure → sq_matrix n ℤ_[p]) → sq_matrix n ℂ} (s : is_axiomatic_p_adic_lfun S) (u : p_adic_field_data p) {ρ : fixed_weight_structure → sq_matrix n ℤ_[p]} (r : u.structure_lt_m ∅ ρ) (P : sq_matrix n ℂ) (w : ℤ)
    (m : ∀ i j, P i j ∈ u.j.range) (h : ∀ σ ∈ u.G ∅, P * (pos_sqrt_matrix (ρ σ)).map u.j = u.j (Z_F_family p σ).1.1 ^ w • P) :
    P * S u ρ = (w : ℂ) • P := by
  choose h₀ e using m
  obtain rfl : P = (Matrix.of h₀).map u.j := Matrix.ext fun i j => (e i j).symm
  rw [s.galois_image_membership u ∅ ρ _ _ r (empty_set_diagonal_cyclotomic u w) fun σ g => Matrix.map_injective u.j.injective (by
    show Matrix.map _ _ = Matrix.map _ _
    rw [Matrix.map_mul, h σ g, pos_sqrt_matrix, eval2_U_j_scaling, diagonal_map PadicInt.coe_zero, Matrix.map_mul, diagonal_map (map_zero _),
      smul_eq_diagonal_mul]
    congr 2; funext _
    exact ((map_zpow (Units.map (u.j.comp Coe.ringHom).toMonoidHom) (Z_F_family p σ) w) ▸ Units.val_zpow_eq_zpow_val
      (Units.map (u.j.comp Coe.ringHom).toMonoidHom (Z_F_family p σ)) w).symm),
    s.cyc u ∅ _ (fun _ => w) (empty_set_diagonal_cyclotomic u w) fun σ _ z c => by rw [zmod2_sign_decomposition_as_binary_convolution c]; rfl, smul_eq_diagonal_mul]
theorem existence_of_commuting_projection {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} (h : y ∈ D.X) : D.filter_add_step y * D.filter_add_step y = D.filter_add_step y ∧ D.filter_add_step y * D.pm y = 0 ∧ D.pm y * D.filter_add_step y = 0 ∧
    D.pm y * D.pm y = D.pm y ∧ D.pm y - D.filter_add_step y = I • D.embed_right_real y := by
  have c : D.embed_right_real y ^ 3 = -D.embed_right_real y := L.ad_left_cubed_is_neg_self (connectedComponentIn_subset _ _ h)
  have a : D.embed_right_real y ^ 2 = -(I • D.embed_right_real y * I • D.embed_right_real y) := by simp [pow_two, smul_smul]
  have b : I • D.embed_right_real y * (I • D.embed_right_real y * I • D.embed_right_real y) = I • D.embed_right_real y := by
    rw [← neg_neg (I • D.embed_right_real y * I • D.embed_right_real y), ← a, mul_neg, smul_mul_assoc, ← pow_succ', c, smul_neg, neg_neg]
  rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, a]
  generalize I • D.embed_right_real y = B at b
  refine ⟨?_, ?_, ?_, ?_, by module⟩ <;>
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, mul_assoc, b] <;> module
theorem specialization_condition_convergence (stratified_image_dimension_bound : is_p_adic_int_cond) (tor : H.existence_x) (char_p_of : expressible_by_small_shifted_circuit.existence_of_coprime_valuation) (good : expressible_by_small_shifted_circuit.base_data_existence_prop) (opaque_long_chain_implication : exists_axiomatic_p_adic_lfun) (final_classification : base_axioms) (co_exp_ad_eq_xi : period_axiom) (cyc : unit_exponent_frobenius_condition) (S : zeta_measure_structure)
    (h_uniform_liftability : filtration_structure_module_map_teichmuller_2.uniform_liftability S) (con : stability_implies_membership S) : specialization_condition_p_adic_galois_framework S := fun D ite_choice y k opaque_X_property_from_group_data r height_zero_real => by
  obtain ⟨g, c, ζ, z, h_uniform_liftability⟩ := h_uniform_liftability D ite_choice
  obtain ⟨c', ζ', z', con⟩ := con D ite_choice
  obtain ⟨c'', -, cyc⟩ := cyc D (S.C D) g ite_choice
  have le : D.minimal_sub_object D.y₀ ≤ g.𝔱 := sInf_le g.tower_one_lower_bound.1.2
  have cm : D.matrix_entrywise_bounded_analytic D.y₀ := ⟨g.tower_one_lower_bound.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.tower_one_lower_bound.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K, -, vanishing_set_function_family, -, hK, -⟩ := tor D _ cm
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, triangular_action_conditions, h_mu_property⟩ := (good D (S.C D)).1 k y opaque_X_property_from_group_data
  haveI := opaque_X_property_from_group_data.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := char_p_of (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have tower_one_lower_bound : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have lifting_with_ring_hom : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have choice_q_H_pi_bound : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have m_divisible_by_three : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := h_uniform_liftability p v (by omega) one.1 (fx _ (lifting_with_ring_hom _ (.inl rfl)))
  obtain ⟨u, matrix_of_pair_index, extended_dimension_count⟩ := final_classification.1 p e.toLoc
  have nat_poly_bound_growth_bound_predicates : product_dimension_structure u e.w := fun x => by rw [matrix_of_pair_index]; exact e.valuation_power_set_bound x
  have t_is_divisible_by_p : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    height_range_card stratified_image_dimension_bound u (by omega) (by rw [matrix_of_pair_index]; exact one.2 a ha)
  have lift_affine_point : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := t_is_divisible_by_p a ha; exact (u.hj b).1
  obtain ⟨good_parameters_condition, property_embedding_monotone_in_R⟩ := opaque_long_chain_implication p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (co_exp_ad_eq_xi D (S.C D) p good_parameters_condition property_embedding_monotone_in_R).1 u y ⟨opaque_X_property_from_group_data.1, lift_affine_point _ (l1 opaque_X_property_from_group_data.2.2.1), fun i j => lift_affine_point _ (l1 (opaque_X_property_from_group_data.2.2.2 i j))⟩
  obtain ⟨lattice_height_bound, t₀, -⟩ := (co_exp_ad_eq_xi D (S.C D) p good_parameters_condition property_embedding_monotone_in_R).1 u _ ⟨h₀.1, lift_affine_point _ (choice_q_H_pi_bound h₀.2.2.1), fun i j => lift_affine_point _ (choice_q_H_pi_bound (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ := cyc p e eg (by omega)
  have e₀ : lattice_height_bound = (-ε) • I • unit_conjugate D.y₀ := by
    obtain ⟨-, ρ, mk, ad_scaling_real_extended, a⟩ := t₀
    obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := existence_of_commuting_projection h₀.1
    have f := fun σ h => cyc u matrix_of_pair_index extended_dimension_count σ h _ _ (cyclotomic_character_satisfies_relation σ) (mk σ h)
    have m1 := fun i j => t_is_divisible_by_p _ (m_divisible_by_three (hK i j).1)
    have double_poly_map := fun i j => t_is_divisible_by_p _ (m_divisible_by_three (hK i j).2)
    have w_of_EE_identity := wt property_embedding_monotone_in_R u ad_scaling_real_extended _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have w_of_WEx_identity := wt property_embedding_monotone_in_R u ad_scaling_real_extended _ (-ε) double_poly_map fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, two_pow_le_ack_three, pow_four_le_two_pow, mul_one]; module
    have W_cubed_zero := wt property_embedding_monotone_in_R u ad_scaling_real_extended (1 - D.filter_add_step D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (double_poly_map i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, mul_one, one_mul, zpow_zero]; module
    apply L.ad_L_injective_char_zero (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.ad_smul_linear_bilinear_symplectic_bounds, L.ad_smul_linear_bilinear_symplectic_bounds]
    rw [sub_mul, sub_mul, one_mul, w_of_EE_identity, w_of_WEx_identity] at W_cubed_zero
    show _ = _ • I • D.embed_right_real D.y₀
    rw [← ad_H_is_diagonalizable]; push_cast at W_cubed_zero ⊢
    linear_combination (norm := module) W_cubed_zero
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.M_of.gamma_component_divisibility.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w good_parameters_condition Q _ y lattice_height_bound θ (by omega) (by rw [matrix_of_pair_index]; exact one.1) (t_is_divisible_by_p _ (lifting_with_ring_hom _ (.inr rfl))) nat_poly_bound_growth_bound_predicates property_embedding_monotone_in_R q ⟨i, ch⟩
      (valuation_implies nat_poly_bound_growth_bound_predicates (by rw [matrix_of_pair_index]; exact h_mu_property p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, ad_scaling_real_extended, a⟩ := t
    obtain ⟨x, x1, c0_prime_bound⟩ := filtration_structure_module_map_teichmuller_2.fixed_element_in_adjoin k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact property_embedding_monotone_in_R.loc u {x} ρ Q ⟨integrality_transfer_through_injective_map u x1, ad_scaling_real_extended.2.1, fun σ h τ h' => ad_scaling_real_extended.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, bound_iterated, k_leq_R_bound⟩ := ad_scaling_real_extended.2.2.2 η h; ⟨b, bound_iterated, fun σ h => k_leq_R_bound σ (s h)⟩⟩
      fun σ h => v σ _ (c0_prime_bound σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end almost_complex_lattice_automorphic.p_adic_galois_framework.A
