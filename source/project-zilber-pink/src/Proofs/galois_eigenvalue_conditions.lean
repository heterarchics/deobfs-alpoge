import Proofs.cyclotomic_character
import Proofs.valuation_product_bounds
import Proofs.bounded_lattice_approximation_2
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework.G
open Matrix Complex Polynomial Finset almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open frobenius_lift_framework (rule_entry map_int_to_rat Eqv)
open filtration_structure_module_map_teichmuller_2 (is_maximal_toroidal_subalgebra is_toroidal_homomorphism)
open matrix_degree_bounded (le_pow_base_bound)
open Top (filtration_structure_filtration_weight_decomposition)

def good_condition_definition_galois_eigenvalue_conditions (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∀ 𝔱 x, is_maximal_toroidal_subalgebra D 𝔱 x → ∃ (k : filtration_structure_filtration_weight_decomposition) (N : ℕ), FiniteDimensional ℚ k ∧ 0 < N ∧
  ∀ (p : ℕ) [Fact p.Prime] (u : p_adic_field_data p), ¬ p ∣ N → One u.v k → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : sq_matrix D.n ℤ_[p]), acts_as_p_power_frobenius σ z →
    structure_special_element_closure_congruence (S.C D) σ x x a → (pos_sqrt_matrix a).map u.j = 1 + ((u.j z.1.1)⁻¹ - 1) • D.filter_add_step x + (u.j z.1.1 - 1) • D.pm x

variable {n : ℕ} {δ : sq_matrix n ℚ} {b : ℂ} {z : vec_2 n ℂ}
theorem map_commutes_with_aeval_galois_eigenvalue_conditions (P : ℚ[X]) : le_pow_base_bound (aeval δ P) = aeval (le_pow_base_bound δ) (P.map (algebraMap ℚ ℂ)) :=
  ((aeval_map_algebraMap ℂ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)).symm
theorem ev (h : le_pow_base_bound δ *ᵥ z = b • z) (P : ℚ[X]) : le_pow_base_bound (aeval δ P) *ᵥ z = aeval b P • z := by rw [map_commutes_with_aeval_galois_eigenvalue_conditions, aeval_eigenvector_eigenvalue_galois_descent_and_valuation_bounds h, eval_map_algebraMap]
theorem lt_a_zero_eq_zero : le_pow_base_bound (0 : sq_matrix n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem eigenvalue_characterization_galois_eigenvalue_conditions : b ∈ scaling_factor_existence δ ↔ ∃ z ≠ 0, le_pow_base_bound δ *ᵥ z = b • z := ⟨fun h => by
  obtain ⟨z, z0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly (le_pow_base_bound δ) b).symm.trans
    ((congrArg (Polynomial.eval b) (charpoly_map δ (algebraMap ℚ ℂ))).trans ((eval_map_algebraMap _ b).trans
      (aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly_dvd_charpoly δ) (mem_rootSet.1 h).2))))
  exact ⟨z, z0, by rw [sub_mulVec, sub_eq_zero] at e; rw [← e]; exact _root_.funext fun i => by simp [mulVec_diagonal]⟩,
  fun ⟨z, z0, e⟩ => mem_rootSet.2 ⟨minpoly.ne_zero_of_finite ℚ δ, (smul_eq_zero.1 ((ev e _).symm.trans (by
    rw [minpoly.aeval, lt_a_zero_eq_zero, zero_mulVec]))).resolve_right z0⟩⟩
theorem valuation_bound_on_matrix_vector_product {p : ℕ} {v : rule_entry p} {A : sq_matrix n ℂ} {r s : ℝ} (h : ∀ i j, v.ν (A i j) ≤ r) (k : ∀ i, v.ν (z i) ≤ s) (i : Fin n) :
    v.ν ((A *ᵥ z) i) ≤ r * s :=
  have height_zero_real := (v.ν.nonneg _).trans (h i i)
  sum_induction (s := univ) _ (fun x => v.ν x ≤ r * s) (fun _ _ a b => (v.le_add_dup _ _).trans (max_le a b))
    (v.ν.map_zero.trans_le (mul_nonneg height_zero_real ((v.ν.nonneg _).trans (k i)))) fun c _ =>
      (map_mul _ _ _).trans_le (mul_le_mul (h i c) (k c) (v.ν.nonneg _) height_zero_real)

theorem good_condition_holds_under_hypotheses (opaque_implication_3 : transfer_structure_congruence.diophantine_approximation_and_covering) (sep : uniqueness_via_bilinear_form) (property_N : unit_eigenvalue_condition) (fin : exists_torsion_bound) (good : base_data_existence_prop) (S : zeta_measure_structure) (ord : power_series_order_bound S) : good_condition_definition_galois_eigenvalue_conditions S :=
    fun D ite_choice 𝔱 x mt => by
  obtain ⟨k₁, _, ord⟩ := ord D ite_choice
  obtain ⟨δ, sp, to_mvpolynomial, P, hP⟩ := sep D 𝔱 x mt
  obtain ⟨N, triangular_action_conditions, ord⟩ := ord 𝔱 x δ mt sp
  have le : D.minimal_sub_object x ≤ 𝔱 := sInf_le mt.1.2
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 x ⟨mt.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (mt.2 b).1 (le hb) a (le ha))⟩
  have := h₀.2.1
  have := (conjugates_finite δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := scaling_factor_existence δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨k, _, opaque_X_property_from_group_data, l⟩ : ∃ k : filtration_structure_filtration_weight_decomposition, FiniteDimensional ℚ k ∧ (S.C D).monotone_predicate_le k x ∧ k₁ ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ) ≤ k :=
    ⟨k₀ ⊔ _, inferInstance, ⟨h₀.1, inferInstance, le_sup_left (a := k₀) h₀.2.2.1, fun i j => le_sup_left (a := k₀) (h₀.2.2.2 i j)⟩,
      le_sup_right⟩
  choose! u mk using (opaque_implication_3 D _ k x opaque_X_property_from_group_data).2.1
  have nm : ∀ ψ, is_toroidal_homomorphism D 𝔱 ψ → ∀ b ∈ scaling_factor_existence ψ, ‖b‖ = 1 := fun ψ h => (property_N D x mt.1.1 ψ h.1.1 h.2.1 (real_span_le_iff (W := LinearMap.eqLocus
    (map_to_real_x ψ).mulVecLin LinearMap.id).2 (fun a m => (coe_matrix_vecMul_commute ψ a).trans (congrArg int_to_rat_coe (h.2.2 a m))) mt.1.2.2)).2.2.1
  have eA : ∀ {z b}, le_pow_base_bound δ *ᵥ z = b • z → D.embed_right_real x *ᵥ z = P.eval b • z := fun h => hP ▸ aeval_eigenvector_eigenvalue_galois_descent_and_valuation_bounds h P
  have : ∀ b, ∃ w : ℤ, (w = 0 ∨ w = 1 ∨ w = -1) ∧ (b ∈ scaling_factor_existence δ → P.eval b = -I * w) := fun b => by
    by_cases m : b ∈ scaling_factor_existence δ; swap
    · exact ⟨0, .inl rfl, fun x => (m x).elim⟩
    obtain ⟨z, z0, e⟩ := eigenvalue_characterization_galois_eigenvalue_conditions.1 m
    have c := congrArg (· *ᵥ z) (show D.embed_right_real x ^ 3 = -D.embed_right_real x from ad_left_cubed_is_neg_self (bounded_lattice_approximation.mem_limit_set_implies_in_domain mt.1.1))
    simp only [pow_three, ← mulVec_mulVec, eA e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at c
    replace c := smul_left_injective ℂ z0 c
    rcases mul_eq_zero.1 (show P.eval b * ((P.eval b + I) * (P.eval b - I)) = 0 by
      linear_combination c - P.eval b * I_mul_I) with h | h
    · exact ⟨0, .inl rfl, fun _ => by simp [h]⟩
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨1, .inr (.inl rfl), fun _ => by simp [eq_neg_of_add_eq_zero_left h]⟩
    · exact ⟨-1, .inr (.inr rfl), fun _ => by simp [sub_eq_zero.1 h]⟩
  choose wt W_cubed_zero hw using this
  have cg := fun M m => (fin D _ k x opaque_X_property_from_group_data M m).1
  have mu : ∀ M, 0 < M → ∀ σ σ', stabilizer_of_coloring k σ → stabilizer_of_coloring k σ' → congruent_mod_n M (u (σ * σ') M) (u σ M * u σ' M) := fun M m σ σ' h h' =>
    cg M m _ _ _ (mk _ ((of_lb_and k).mul_mem h h')) ((S.C D).mul _ _ _ _ _ _ _ (mk _ h') (mk _ h))
  obtain ⟨N', height_bound_implications, H⟩ := existence_of_approximate_eigenvalue_function (δ := δ) (wt := wt) (k := k) (u := u) triangular_action_conditions (fun b m => ⟨l (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m, by
      obtain ⟨z, z0, e⟩ := eigenvalue_characterization_galois_eigenvalue_conditions.1 m
      have st : ∀ (A : sq_matrix D.n ℝ) (c : ℂ), A.map ofReal *ᵥ z = c • z → A.map ofReal *ᵥ star z = star c • star z := fun A c h => by
        rw [← star_smul, ← h]; exact _root_.funext fun i => by simp [mulVec, dotProduct]
      have e1 := (eA (st (map_to_real_x δ) b e)).symm.trans ((congrArg (· *ᵥ star z) (ad_complex_lifts_real x)).trans (st _ _ ((congrArg (· *ᵥ z) (ad_complex_lifts_real x)).symm.trans (eA e))))
      replace e1 := smul_left_injective ℂ (star_ne_zero.2 z0) e1
      rw [show star b = b⁻¹ from (Complex.inv_eq_conj (nm δ sp.1 b m)).symm, hw b m, hw _ (ad_action_inverse (P := 0) m (nm δ sp.1 b m)).1] at e1
      exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (e1.trans (by simp)))⟩)
    (fun σ h => ((S.C D).wf _ _ _ _ (mk σ h)).2.2.1) (fun M m => ⟨mu M m, (fin D _ k x opaque_X_property_from_group_data M m).2.imp fun E h =>
      ⟨h.1, fun σ a b => h.2 σ _ b (mk σ a)⟩⟩) fun q w nd o => by
      obtain ⟨ψ, i, e, s⟩ := ord q w _ nd (o.mono l) (mk _ o.span_implies)
      obtain ⟨Q, rfl⟩ := to_mvpolynomial ψ i
      refine ⟨Q, fun b m => ?_, e⟩
      obtain ⟨z, z0, h⟩ := eigenvalue_characterization_galois_eigenvalue_conditions.1 m
      exact ⟨nm _ i _ (eigenvalue_characterization_galois_eigenvalue_conditions.2 ⟨z, z0, ev h Q⟩), s z _ _ z0 (by
        rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, show ad D.L ℂ (unit_conjugate x) *ᵥ z = _ from eA h, hw b m, smul_smul, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]) (ev h Q)⟩
  refine ⟨k, N', ‹_›, height_bound_implications, fun p _ U nd o σ g ζ a ch ⟨w, complement_wrt_subalgebra_sup, ha⟩ => ?_⟩
  obtain ⟨l, H⟩ := H p U.v nd o
  have fintype_inst : stabilizer_of_coloring k σ := fun c m => A.galois_fixed_by_valuation_approximation U.v g.1 (o.2 c m)
  refine separable_matrix_eigenvalue_uniqueness sp.2.2.1.map ((map_commutes_with_aeval_galois_eigenvalue_conditions _).symm.trans (by rw [minpoly.aeval, lt_a_zero_eq_zero])) fun b z h _ => ?_
  rcases eq_or_ne z 0 with rfl | z0
  · rw [mulVec_zero, mulVec_zero]
  have m := eigenvalue_characterization_galois_eigenvalue_conditions.2 ⟨z, z0, h⟩
  refine Eq.trans (b := U.j ζ.1.1 ^ wt b • z) ?_ (by
    have e := eA h
    simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul,
      hw b m, smul_smul]
    rcases W_cubed_zero b with t | t | t <;> simp only [t, zpow_zero, zpow_one, _root_.zpow_neg, Int.cast_zero, Int.cast_one, Int.cast_neg,
      mul_neg, neg_mul, mul_one, mul_zero, neg_neg, I_mul_I] <;> module)
  obtain ⟨c, i, c1, integer_matrix_one⟩ := algebraic_fixed_point U.v z0
  refine smul_right_injective _ (left_ne_zero_of_mul_eq_one c1) ?_
  replace h : le_pow_base_bound δ *ᵥ (c • z) = b • c • z := by rw [mulVec_smul, h, smul_comm]
  simp only [← mulVec_smul, smul_comm c]
  generalize c • z = z at h integer_matrix_one
  refine _root_.funext fun i => sub_eq_zero.1 (U.v.ν.eq_zero.1 ((U.v.ν.nonneg _).eq_of_not_lt' fun t => ?_))
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := exists_pow_lt_of_lt_one t (units_map_uniformizer U.v)
  refine left_kernel_of_one_minus_eps.not_ge (le_trans ?_ (pow_le_pow_of_le_one (U.v.ν.nonneg _) (units_map_uniformizer U.v).le J.le_succ))
  have M0 := pow_pos U.v.hp.1.pos (J + 1)
  have r1 : U.v.ν p ^ (J + 1) < 1 := pow_lt_one₀ (U.v.ν.nonneg _) (units_map_uniformizer _) J.succ_ne_zero
  let κ := U.j.comp PadicInt.Coe.ringHom
  have dvd_map : ∀ {y : ℤ_[p]}, (p : ℤ_[p]) ^ (J + 1) ∣ y → U.v.ν (κ y) ≤ U.v.ν p ^ (J + 1) := by
    rintro _ ⟨y, rfl⟩
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow]
    exact mul_le_of_le_one_right (by positivity) ((U.hj _).2.trans_le y.2)
  have mk_derivative_from_leibniz : ∀ {A B : sq_matrix D.n ℤ}, congruent_mod_n (p ^ (J + 1)) A B → ∀ i j, U.v.ν ((A.map Int.cast - B.map Int.cast : sq_matrix D.n ℂ) i j) ≤ U.v.ν p ^ (J + 1) :=
    fun {A B} h i j => by simpa using dvd_map (y := ((A - B) i j : ℤ)) (by simpa using map_dvd (Int.castRingHom ℤ_[p]) (h i j))
  have ap : ∀ y : ℤ_[p]ˣ, U.v.ν (κ y ^ wt b) = 1 ∧ U.v.ν ((y.1.appr (J + 1) : ℂ) ^ wt b / κ y ^ wt b - 1) ≤ U.v.ν p ^ (J + 1) := fun y => by
    have one_le_y_x : U.v.ν (κ y) = 1 := (U.hj _).2.trans (PadicInt.norm_units y)
    refine ⟨by rw [map_zpow₀, one_le_y_x, _root_.one_zpow], div_zpow _ (κ y) _ ▸ valuation_int_power_bound r1 ?_ _⟩
    rw [div_sub_one (U.v.ν.ne_zero_iff.1 (one_le_y_x.trans_ne one_ne_zero)), map_div₀, one_le_y_x, div_one, U.v.ν.map_sub, ← map_natCast κ, ← map_sub]
    exact dvd_map (Ideal.mem_span_singleton.1 (PadicInt.appr_spec _ _))
  obtain ⟨l1, H1⟩ := H U.v.σ J _ o.span_implies ⟨one_pos, fun y _ h => (pow_one p).symm ▸ (U.v.fr y).2 h⟩ (A.cyclotomic_character_satisfies_relation _ _) b m
  obtain ⟨-, H2⟩ := H (σ * U.v.σ) J (ζ.1.appr (J + 1) * (A.Z_F_family p U.v.σ).1.appr (J + 1)) ((of_lb_and k).mul_mem fintype_inst o.span_implies)
    ⟨one_pos, fun y _ h => by
      obtain ⟨c, m, e⟩ := U.div_p_in_V.2 _ ((U.v.fr y).1.trans_le h)
      have := Top.galois_span_eigenvectors.nonarchimedean_add_le U.v.le_add_dup (Top.galois_span_eigenvectors.nonarchimedean_sub_lt U.v.le_add_dup ((g.1 _).trans_lt e) e) ((U.v.fr y).2 h)
      rwa [map_sub σ, g.2.1 c m, sub_sub_sub_cancel_right, sub_add_sub_cancel, ← congrArg (y ^ ·) (pow_one p)] at this⟩
    (fun y h => (congrArg σ (A.cyclotomic_character_satisfies_relation _ _ y h)).trans (by rw [map_pow, ch _ y h, pow_mul])) b m
  obtain ⟨a1, a2⟩ := ap (A.Z_F_family p U.v.σ)
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := ap ζ
  replace a2 := Top.galois_span_eigenvectors.big_o_add_one U.v.le_add_dup (a2.trans_lt r1)
  rw [add_sub_cancel, map_div₀, a1, div_one] at a2
  rw [div_sub_one (U.v.ν.ne_zero_iff.1 (bound_iterated.trans_ne one_ne_zero)), map_div₀, bound_iterated, div_one] at k_leq_R_bound
  have un : ∀ y, U.v.ν (l b * ((A.Z_F_family p U.v.σ).1.appr (J + 1) : ℂ) ^ wt b * y) = U.v.ν y := fun y => by
    rw [map_mul, map_mul, l1, a2, one_mul, one_mul]
  have ad : ∀ {y y'}, U.v.ν y ≤ U.v.ν p ^ (J + 1) → U.v.ν y' ≤ U.v.ν p ^ (J + 1) → U.v.ν (y + y') ≤ U.v.ν p ^ (J + 1) :=
    fun a b => (U.v.le_add_dup _ _).trans (max_le a b)
  have s1 := (un _).trans_le ((valuation_bound_on_matrix_vector_product (A := (pos_sqrt_matrix a).map U.j - (w _).map Int.cast) (fun i j => (congrArg U.v.ν ((map_sub κ _ _).trans
    (congrArg (_ - ·) (map_intCast κ _)))).symm.trans_le (dvd_map (ha _ i j))) integer_matrix_one i).trans_eq (mul_one _))
  have s2 := (un _).trans_le ((valuation_bound_on_matrix_vector_product (mk_derivative_from_leibniz (cg _ M0 _ _ _ complement_wrt_subalgebra_sup (mk σ fintype_inst))) integer_matrix_one i).trans_eq (mul_one _))
  have cancellation_mod_three := (valuation_bound_on_matrix_vector_product (A := (u σ (p ^ (J + 1))).map Int.cast) (fun _ _ => Top.galois_span_eigenvectors.integer_bound U.v.le_add_dup _) (H1 z h integer_matrix_one) i).trans_eq (one_mul _)
  have existence_bound_nat_param := (valuation_bound_on_matrix_vector_product (mk_derivative_from_leibniz (mu _ M0 _ _ fintype_inst o.span_implies)) integer_matrix_one i).trans_eq (mul_one _)
  have iterated_ack_right_bound := (un _).trans_le (((map_mul _ _ (z i)).trans_le (mul_le_of_le_one_right (U.v.ν.nonneg _) (integer_matrix_one i))).trans k_leq_R_bound)
  refine (un _).symm.trans_le ((congrArg U.v.ν ?_).trans_le (ad (ad (Top.galois_span_eigenvectors.sub_eval_monotone U.v.le_add_dup (Top.galois_span_eigenvectors.sub_eval_monotone U.v.le_add_dup (ad s1 s2) cancellation_mod_three) existence_bound_nat_param)
    (H2 z h integer_matrix_one i)) iterated_ack_right_bound))
  rw [show (u σ _ * u U.v.σ _).map (Int.cast : ℤ → ℂ) = _ * _ from Matrix.map_mul (f := Int.castRingHom ℂ)]
  simp only [sub_mulVec, mulVec_sub, mulVec_smul, ← mulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_zpow,
    Int.coe_castRingHom]
  change _ * (_ - κ ζ ^ wt b * _) = _
  ring

end almost_complex_lattice_automorphic.p_adic_galois_framework.G
