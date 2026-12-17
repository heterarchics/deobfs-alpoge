import Proofs.galois_adjugate_valuation
import Proofs.galois_fixed_field_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry OpSubgroupStructure Eqv map_int_to_rat is_clearable_by_scaling dvd_map)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [hp : Fact p.Prime] {e : p_adic_data_structure D C p}
theorem approximation_subgroup_membership_from_level3 {k : sq_matrix D.n (contraction_like_map p)} (h : k ∈ unit_approximation_set D p 3) : k ∈ e.good_p_adic_elements := ⟨1, 1, k, h, positive_d, by rw [map_preserves_one_p_adic_valuation_galois_2, Matrix.one_mul],
  fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [matrix_degree_bounded.le_pow_base_bound, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
omit hp in
theorem modular_set_implies_condition {k : sq_matrix D.n (contraction_like_map p)} (h : k ∈ unit_approximation_set D p 3) (q : primes_neq_p p) : norm_bounded_by_p_adic_valuation_galois_2 q 1 k ∧ norm_bounded_by_p_adic_valuation_galois_2 q 1 k⁻¹ :=
  ⟨(equiv_iff_valuation.1 h.2.1 q).integral_of_close_and_integral (nat_le_pow_T q 3) rho_identity_quotient_lift_trivial, by simpa using equiv_iff_valuation.1 h.2.2 q⟩
theorem denominator_one_implies_unit {n j : ℕ} {β : sq_matrix n ℚ} (h : ∀ i i', (((p ^ j : ℕ) : ℚ) * β i i').den = 1) (q : primes_neq_p p) : norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p β) := fun i i' => by
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (Rat.coe_int_num_of_den_eq_one (h i i'))
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, Nat.cast_pow, Rat.cast_pow, norm_mul, norm_pow, p_is_nonunit hp.out q,
    one_pow, one_mul] at this
  exact this.ge.trans (IsUltrametricDist.norm_intCast_le_one _ _)
omit hp in
theorem condition_implies_p_adic_valuation_galois_2 {N : ℕ} {θ : sq_matrix D.n ℚ} (h : matrix_degree_bounded.multiplier_structure D D N θ) : is_clearable_by_scaling N θ := by
  obtain ⟨h0, -, β, -, h1, -, h2⟩ := h
  refine ⟨h0, right_ne_zero_of_mul (a := β.det) (by rw [← det_mul, h1, det_one]; exact one_ne_zero),
    .of fun i j => (N * θ i j).num, .of fun i j => (N * β i j).num,
    Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 i j).1, ?_⟩
  rw [inv_eq_left_inv h1]
  exact Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 j i).2
omit hp in
theorem binomial_coefficient_divisibility {c k : ℕ} (hk : 0 < k) : dvd_map c p * k ∣ dvd_map (c * k) p := by
  have h : c ≤ c * k := Nat.le_mul_of_pos_right c hk
  unfold dvd_map
  rw [mul_right_comm, mul_right_comm c]
  exact mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow p h)) ((Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ h).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right h)))
def right_divisibility (e : p_adic_data_structure D C p) (r₀ c c' : ℕ) : Prop := (∀ x 𝔱 (f : ℕ) u, c ∣ f → is_maximal_toroidal_subalgebra D 𝔱 x → C.is_Galois_equivariant_pair (e.v.σ ^ f) x x u →
  ∃ δ, is_toroidal_homomorphism D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, OpSubgroupStructure p M → Eqv p M δ (map_int_to_rat (u M))) ∧
  ∀ x 𝔱 δ' (g : sq_matrix D.n (contraction_like_map p)) (f : ℕ), 0 < f → is_maximal_toroidal_subalgebra D 𝔱 x → is_toroidal_homomorphism D 𝔱 δ' → Lie.is_good_transform D.L g → (∀ a ∈ 𝔱, g *ᵥ combined_param p a = combined_param p a) →
    g ^ f = semiconj_map p δ' → ∃ δ, is_toroidal_homomorphism D 𝔱 δ ∧ δ ^ f = δ' ^ c' ∧ ∀ q, q.1.1 ∣ r₀ → (semiconj_map p δ).map (· q) = (g ^ c').map (· q)
def lie_subalgebra_carrier_condition (e : p_adic_data_structure D C p) : Prop := ∀ a ∈ e.good_p_adic_elements, Lie.is_good_transform D.L a ∧ a⁻¹ ∈ e.good_p_adic_elements ∧ ∀ b ∈ e.good_p_adic_elements, a * b ∈ e.good_p_adic_elements
theorem lie_subalgebra_carrier_condition.action_preserves_membership (G : lie_subalgebra_carrier_condition e) {a} (h : a ∈ e.good_p_adic_elements) : a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 :=
  have := (isUnit_iff_isUnit_det a).1 (G a h).1.1
  ⟨mul_nonsing_inv a this, nonsing_inv_mul a this⟩
variable {Y c₀ Λ} {P : triplet_structure e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : nat_le_mul_class D.n} {r₀ c c' : ℕ}
theorem frobenius_structure.integral_element_existence_p_adic_valuation_galois_2 (R : right_divisibility e r₀ c c') (h3 : 3 < p) (embed_to_r_vector : frobenius_structure Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : is_maximal_toroidal_subalgebra D 𝔱 Z.y) :
    ∃ δ, is_toroidal_homomorphism D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ (f * c) • δ) ∧ semiconj_map p δ * Z.a = Z.a * γ ^ (f * c) := by
  obtain ⟨u, u', h1, h2, h4⟩ := embed_to_r_vector.frob.2.2.2 c
  obtain ⟨δ, i, j, k⟩ := R.1 _ 𝔱 _ u (dvd_mul_left c f) m h1
  refine ⟨δ, i, j, ?_⟩
  rw [← h4, prime_gt_three_implies_equal hp.out h3 fun M l => equiv_iff_valuation.2 fun q =>
    (equiv_iff_valuation.1 (equiv_of_eqv hp.out (k M l)) q).trans (equiv_iff_valuation.1 (h2 M l.1 l.2.2) q)]
theorem frobenius_structure.opaque_composition_claim (R : right_divisibility e r₀ c c') (G : lie_subalgebra_carrier_condition e) (h3 : 3 < p) (hc : 0 < c) (hγ : γ ∈ unit_approximation_set D p 3)
    (embed_to_r_vector : frobenius_structure Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : is_maximal_toroidal_subalgebra D 𝔱 Z.y) (ta : bounded_growth_subalgebra Z.a 𝔱 γ) {x w' E j} (mv : projector_pair_structure (p ^ j) ⟨x, w'⁻¹, E⟩ Z)
    (k : ℕ) : ∃ α β : sq_matrix D.n ℚ, D.Hom D α ∧ D.Hom D β ∧ β * α = 1 ∧ α * β = 1 ∧ is_clearable_by_scaling (p ^ j) α ∧ Z.a = semiconj_map p α * w'⁻¹ ∧
      w'⁻¹ * w' = 1 ∧ (∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 w'⁻¹) ∧ is_maximal_toroidal_subalgebra D (𝔱.map β.mulVecLin) x ∧
      (∀ g, bounded_growth_subalgebra Z.a 𝔱 g ↔ ∀ z ∈ 𝔱.map β.mulVecLin, g *ᵥ w' *ᵥ combined_param p z = w' *ᵥ combined_param p z) ∧
      ∃ δ, is_toroidal_homomorphism D (𝔱.map β.mulVecLin) δ ∧ IsIntegral ℤ ((p : ℚ) ^ (c' * k) • δ) ∧
        w' * semiconj_map p (δ ^ (f * c)) = γ ^ (c' * k * (f * c)) * w' ∧
        ∀ q : primes_neq_p p, q.1.1 ∣ r₀ → (w' * semiconj_map p δ).map (· q) = (γ ^ (c' * k) * w').map (· q) := by
  obtain ⟨α, hα, eval_mv_poly_map, idempotent_commutes_with_a, -⟩ := mv
  have dα := condition_implies_p_adic_valuation_galois_2 hα
  obtain ⟨-, a, β, b', e1, e2, den⟩ := hα
  have hz := approximation_subgroup_membership_from_level3 (e := e) embed_to_r_vector.on.1
  obtain ⟨integer_matrix_one, total_scale⟩ := G.action_preserves_membership hz
  have q_bracket_bound : semiconj_map p β * semiconj_map p α = 1 := by rw [← map_preserves_multiplication_p_adic_valuation_galois_2, e1, map_preserves_one_p_adic_valuation_galois_2]
  have g_inverse_lipschitz : w'⁻¹ = semiconj_map p β * Z.a := by rw [idempotent_commutes_with_a, ← Matrix.mul_assoc, q_bracket_bound, Matrix.one_mul]
  have eventually_property_c_at_top : w'⁻¹ * (Z.a⁻¹ * semiconj_map p α) = 1 := by rw [g_inverse_lipschitz, Matrix.mul_assoc, ← Matrix.mul_assoc Z.a, integer_matrix_one, Matrix.one_mul, q_bracket_bound]
  have bounded_height_and_index_main_implication : w'⁻¹ * w' = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_nonsing_inv_iff.1 (IsUnit.of_mul_eq_one _ eventually_property_c_at_top)))
  have nonzero_weight_existence_main_implication_chains_2 : w' * semiconj_map p β = Z.a⁻¹ := by
    rw [← Matrix.mul_one (w' * _), ← integer_matrix_one, Matrix.mul_assoc, ← Matrix.mul_assoc _ Z.a, ← g_inverse_lipschitz, ← Matrix.mul_assoc,
      mul_eq_one_comm.1 bounded_height_and_index_main_implication, Matrix.one_mul]
  have h_weight_2 : Z.a⁻¹ * semiconj_map p α = w' := by rw [← nonzero_weight_existence_main_implication_chains_2, Matrix.mul_assoc, q_bracket_bound, Matrix.mul_one]
  have hF : 0 < f * c := Nat.mul_pos embed_to_r_vector.frob.1 hc
  obtain ⟨δ', i', j', k'⟩ := embed_to_r_vector.integral_element_existence_p_adic_valuation_galois_2 R h3 m
  have hg : ∀ n : ℕ, (Z.a * γ * Z.a⁻¹) ^ n = Z.a * γ ^ n * Z.a⁻¹ := fun n => (map_pow (matrix_conjugate integer_matrix_one total_scale) γ n).symm
  have hw : ∀ n : ℕ, w' * (semiconj_map p β * (Z.a * γ * Z.a⁻¹) ^ n * semiconj_map p α) = γ ^ n * w' := fun n => by
    rw [hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonzero_weight_existence_main_implication_chains_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, total_scale, Matrix.one_mul,
      Matrix.mul_assoc, h_weight_2]
  have matrix_left_inverse : (Z.a * γ * Z.a⁻¹) ^ (f * c) = semiconj_map p δ' := by rw [hg, ← k', Matrix.mul_assoc, integer_matrix_one, Matrix.mul_one]
  obtain ⟨δ, i, j₁, j₂⟩ := R.2 _ 𝔱 δ' (Z.a * γ * Z.a⁻¹) _ hF m i'
    (G _ ((G _ ((G _ hz).2.2 _ (approximation_subgroup_membership_from_level3 hγ))).2.2 _ (G _ hz).2.1)).1 (fun z h => by rw [← mulVec_mulVec]; exact ta z h) matrix_left_inverse
  have unit_shift_lemma : (δ ^ k) ^ (f * c) = δ' ^ (c' * k) := by rw [← pow_mul, mul_comm, pow_mul, j₁, pow_mul]
  refine ⟨α, β, a, b', e1, e2, dα, idempotent_commutes_with_a, bounded_height_and_index_main_implication, fun q => g_inverse_lipschitz ▸ (denominator_one_implies_unit (fun i i' => (den i' i).2) q).hasDeriv_mul_eventuallyEq (modular_set_implies_condition embed_to_r_vector.on.1 q).1, ?_,
    fun g => ⟨?_, fun h z hz => ?_⟩, β * δ ^ k * α, (i.pow k).map a b' e1 e2, ?_, ?_, fun q hq => ?_⟩
  · have := m.map b' e1 e2
    rwa [eval_mv_poly_map, ← hom_composition_action, e1, hom_identity_action] at this
  · rintro h _ ⟨z, hz, rfl⟩
    have := congrArg (Z.a⁻¹ *ᵥ ·) (h z hz)
    rw [mulVecLin_apply, ← map_smul_compat_p_adic_valuation_galois_2, mulVec_mulVec _ w', nonzero_weight_existence_main_implication_chains_2]
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, total_scale, Matrix.one_mul] using this
  · have := h _ ⟨z, hz, rfl⟩
    rw [mulVecLin_apply, ← map_smul_compat_p_adic_valuation_galois_2, mulVec_mulVec _ w', nonzero_weight_existence_main_implication_chains_2] at this
    rw [← mulVec_mulVec, this, mulVec_mulVec, integer_matrix_one, one_mulVec]
  · have := map_isIntegral_int (matrix_conjugate e1 e2) (is_integral_of_power hF (z := (p : ℚ) ^ (c' * k) • δ ^ k) (by
      rw [smul_pow, unit_shift_lemma, ← pow_mul, mul_comm, pow_mul, ← smul_pow]; exact j'.pow _))
    rwa [show matrix_conjugate e1 e2 _ = β * _ * α from rfl, Matrix.mul_smul, Matrix.smul_mul] at this
  · rw [← hw, show (β * δ ^ k * α) ^ (f * c) = β * _ * α from (map_pow (matrix_conjugate e1 e2) _ _).symm, unit_shift_lemma, map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_multiplication_p_adic_valuation_galois_2, map_pow_eq_pow_p_adic_valuation_galois_2_3, ← matrix_left_inverse,
      ← pow_mul, mul_comm (f * c)]
  · let ev := (Pi.evalRingHom (fun q : primes_neq_p p => ℚ_[q.1.1]) q).mapMatrix (m := Fin D.n)
    show ev (w' * semiconj_map p (β * δ ^ k * α)) = ev (γ ^ (c' * k) * w')
    rw [← hw, map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_multiplication_p_adic_valuation_galois_2, map_pow_eq_pow_p_adic_valuation_galois_2_3, pow_mul]
    simp only [map_mul ev, map_pow ev _ k]
    rw [show ev (semiconj_map p δ) = ev ((Z.a * γ * Z.a⁻¹) ^ c') from j₂ q hq]
omit hp in
theorem monotone_of_G {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {R : Type} [CommRing R] {Λ Λ' : algebraic_group_decomposition.lie_algebra_basis_structure l} {A A' : Subring R} (h : Λ ≤ Λ') (h' : A ≤ A') :
    algebraic_group_decomposition.G H Λ A ≤ algebraic_group_decomposition.G H Λ' A' := sup_le_sup (Submonoid.closure_mono fun _ ⟨ν, u, a, b, c⟩ => ⟨ν, u, h' a, h' b, c⟩)
  (Submonoid.closure_mono fun _ ⟨i, a, b, x, c, d⟩ => ⟨i, a, h b, x, h' c, d⟩)
omit hp in
theorem element_in_G_and_condition {e : Loc p} {Λ b} (h : ∃ k ∈ algebraic_group_decomposition.G e.H Λ e.W.toSubring, b = k * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ) :
    b ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧ e.full_theorem_hypotheses_bundle Λ e.μ b 1 := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨mul_mem (monotone_of_G le_top le_top hk) ((le_sup_left : algebraic_group_decomposition.T _ _ ≤ _) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)),
    one_mem _, k, hk, 1, one_mem _, by rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _)]⟩
theorem bounded_by_power_of_p {n : ℕ} (ν : ℂ → ℝ) (ϱ : sq_matrix n ℂ) : ∃ B : ℕ, ∀ i j, ν (ϱ i j) ≤ p ^ B := by
  obtain ⟨M, h⟩ := (Set.finite_range fun i : Fin n × Fin n => ν (ϱ i.1 i.2)).bddAbove
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt M (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)
  exact ⟨B, fun i j => (h ⟨(i, j), rfl⟩).trans hB.le⟩
omit hp in
theorem orthogonality_at_prime_q.pow {q η} (h : orthogonality_at_prime_q (p := p) D q η) {m : ℕ} (hm : 0 < m) : orthogonality_at_prime_q D q (η ^ m) := fun k hk => by
  rw [← pow_mul]
  exact h _ (Nat.mul_pos hm hk)
omit hp in
theorem mem_real_span_top {n : ℕ} (y : vec_2 n ℝ) : y ∈ real_span_lie (⊤ : nat_le_mul_class n) := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp only [int_to_rat_coe, Pi.single_apply]; split_ifs <;> simp⟩)
theorem shift_le_x.exists_tau_matching_JQ {c x h} (a : shift_le_x P c x h) (u : IsUnit h) : Function.Surjective P.E.mulVec := fun z => by
  obtain ⟨-, -, Q, ⟨d, -, α, ⟨-, -, β, -, -, e2, -⟩, -, -, g_inverse_lipschitz⟩, -, E₀, on, eventually_property_c_at_top⟩ := a
  obtain ⟨z', hz⟩ : h⁻¹ *ᵥ z ∈ LinearMap.range E₀.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ on).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  refine ⟨matrix_degree_bounded.le_pow_base_bound β *ᵥ z', ?_⟩
  rw [← g_inverse_lipschitz, eventually_property_c_at_top, mulVec_mulVec, Matrix.mul_assoc, show matrix_degree_bounded.le_pow_base_bound α * matrix_degree_bounded.le_pow_base_bound β = matrix_degree_bounded.le_pow_base_bound (α * β) from
    (Matrix.map_mul (f := Rat.castHom ℂ)).symm, e2, matrix_degree_bounded.le_pow_base_bound, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one,
    ← mulVec_mulVec, show E₀ *ᵥ z' = _ from hz, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), one_mulVec]
theorem zero_and_trivial_conditions (h : cartan_matrix_condition P b γ) : field_data D ⊤ 0 P.y ∧ weight_support_condition_p_adic_valuation_galois_2 ⊤ 0 ⊤ P := by
  obtain ⟨-, ⟨h, -, u, -, -, c, x, a, -⟩, -⟩ := h
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨⟨⟨hy, fun _ _ _ _ => trivial, mem_real_span_top _⟩, trivial, fun z _ => by simp [ad, cast_vec_int_to_rat], fun _ _ h z _ => h z trivial,
    0, trivial, fun _ _ => trivial⟩, Set.ext fun z => ⟨fun _ _ _ => trivial, fun _ => ?_⟩⟩
  obtain ⟨z', rfl⟩ := a.exists_tau_matching_JQ (u.map e.K.subtype.mapMatrix) z
  refine ⟨z', ⟨by simp [ad], fun x _ => ?_⟩, rfl⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ z')]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, mem_real_span_top _, funext fun j => by
    simp only [unit_conjugate, Pi.single_apply]; split_ifs <;> simp⟩)
omit hp in
theorem commutes_with_span {U : nat_le_mul_class D.n} {t : vec_2 D.n ℚ} {y : vec_2 D.n ℝ} (hy : y ∈ real_span_lie U) (h : ∀ a ∈ U, ad D.L ℚ a *ᵥ t = 0) :
    ad D.L ℝ y *ᵥ int_to_rat_coe t = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    have : ad D.L ℝ (int_to_rat_coe a) = (ad D.L ℚ a).map (Rat.castHom ℝ) := Matrix.ext fun i j => by simp [ad, int_to_rat_coe, Matrix.sum_apply]
    exact funext fun i => this ▸ (RingHom.map_mulVec (Rat.castHom ℝ) _ t i).symm.trans (by rw [h a ha]; simp)
  | zero => simp [ad]
  | add a b _ _ ha hb => rw [show ad D.L ℝ (a + b) = ad D.L ℝ a + ad D.L ℝ b by simp [ad, add_smul, Finset.sum_add_distrib],
      add_mulVec, ha, hb, add_zero]
  | smul r a _ ha => rw [show ad D.L ℝ (r • a) = r • ad D.L ℝ a by simp [ad, Finset.smul_sum, smul_smul], smul_mulVec, ha, smul_zero]
omit hp in
theorem norm_le_total_norm {n : ℕ} {θ z : sq_matrix n ℚ} (h : z ∈ Algebra.adjoin ℚ {θ}) : (minpoly ℚ z).natDegree ≤ (minpoly ℚ θ).natDegree := by
  rw [show minpoly ℚ z = minpoly ℚ (⟨z, h⟩ : Algebra.adjoin ℚ {θ}) from
    minpoly.algHom_eq (Algebra.adjoin ℚ {θ}).val Subtype.val_injective ⟨z, h⟩]
  refine (minpoly.natDegree_le _).trans ?_
  rw [← Subalgebra.finrank_toSubmodule, ← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic (Matrix.isIntegral θ))
    (minpoly.aeval ℚ θ)]
  exact (finrank_span_finset_le_card _).trans ((@Finset.card_image_le _ _ _ _ (_)).trans_eq (Finset.card_range _))
omit hp in
theorem fixed_field_element_exists {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    ∃ z : ℂ, IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  haveI := IntermediateField.finiteDimensional_adjoin_pair h.isIntegral h'.isIntegral
  let ⟨z, a, b⟩ := fixed_element_in_adjoin (IntermediateField.adjoin ℚ {ζ, ζ'})
  ⟨z, a, fun σ e => ⟨b σ e _ (IntermediateField.subset_adjoin _ _ (.inl rfl)), b σ e _ (IntermediateField.subset_adjoin _ _ (.inr rfl))⟩⟩

omit hp in
theorem instance_p_adic_valuation_galois_2 : main_theorem_from_core := by
  rintro S ⟨env, rec, root, height_bound_from_derivations_weight_support_and_adic_conditions, grp, -, property_downward, base, rat, main_result_78, positive_definite_preserved_by, tor, pass, main_existence_with_rank, theta, central_element_fixed_point_property, den, ord, -, -⟩ hb exists_commute D ite_choice r₀ hr h2
  obtain ⟨g, c1, ζ, integer_matrix_one, env⟩ := env D ite_choice
  obtain ⟨nat_matrix_to_real, ζ', hR, total_scale, rec⟩ := rec D ite_choice
  obtain ⟨c_k_in_T, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, power_p_minus_one_in_closure, four_vector_interleave⟩ := fixed_field_element_exists integer_matrix_one total_scale
  obtain ⟨discriminant_coeff, hY, height_bound_from_derivations_weight_support_and_adic_conditions⟩ := height_bound_from_derivations_weight_support_and_adic_conditions D _ g ite_choice
  obtain ⟨c2, -, grp⟩ := grp D _ g ite_choice
  obtain ⟨abs_le_one_cases, -, property_downward⟩ := property_downward D _ g ite_choice
  obtain ⟨main_result_step_three, -, base⟩ := base D _ g ite_choice
  obtain ⟨linear_bound_coefficient, -, rat⟩ := rat D _ g ite_choice
  obtain ⟨main_result_final, -, main_result_78⟩ := main_result_78 D _ g ite_choice
  obtain ⟨main_classification_result, -, positive_definite_preserved_by⟩ := positive_definite_preserved_by D _ g ite_choice
  obtain ⟨secondary_classification_result, -, tor⟩ := tor g.toapprox_condition_A
  obtain ⟨countable_polynomial, hP, pass⟩ := pass D _ g ite_choice
  obtain ⟨combined_symplectic_specialization_result, -, main_existence_with_rank⟩ := main_existence_with_rank D _ g ite_choice
  obtain ⟨c_in_o, -, ord⟩ := ord D _ g ite_choice
  obtain ⟨parameter_growth_conditions_hold, -, hb⟩ := hb D _ g ite_choice
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨sigma_embedding_s_component, den⟩ := den D
  have h0 : 0 < c_k_in_T * (countable_polynomial * nat_matrix_to_real) := by positivity
  obtain ⟨C_map_subtype_commutes, -, exists_commute⟩ := exists_commute r₀ _ hr.out.pos h0 D _ g ite_choice
  refine ⟨_, c1 + nat_matrix_to_real + discriminant_coeff + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final + main_classification_result + secondary_classification_result + countable_polynomial + combined_symplectic_specialization_result + c_in_o + parameter_growth_conditions_hold + C_map_subtype_commutes + r₀, z, h0, power_p_minus_one_in_closure,
    fun p v y u cp submatrix_2 cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (four_vector_interleave _ hz).1
  have G : lie_subalgebra_carrier_condition e := fun a h => ⟨((property_downward p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : right_divisibility e (3 * r₀) nat_matrix_to_real c_k_in_T := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (four_vector_interleave _ hz).2, root p⟩
  obtain ⟨Y, height_bound_from_derivations_weight_support_and_adic_conditions⟩ := height_bound_from_derivations_weight_support_and_adic_conditions p e eg (by omega)
  obtain ⟨E, b, γ, lie_subalgebra_from_embedding, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, h_eta_ne_one, choose_property_2, h_eta_4, eta_lt_quarter⟩ := (positive_definite_preserved_by p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk lie_subalgebra_from_embedding submatrix_2 cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η h_eta_ne_one choose_property_2
  obtain ⟨delta_x_expansion_sum, delta_eq_difference, h_main_implication, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 h_eta_4
  have wn := bs.2.2.2.2.2
  have at_5 := main_result_78 p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, sum_bounded_by_next_growth⟩ := tor p e.toLoc (congrArg local_data_structure_weight_decomposition_proximity.toapprox_condition_A eg) (by omega) b {j ^ m} (element_in_G_and_condition wn).1 at_5.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem delta_x_expansion_sum m, at_5.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) delta_eq_difference), Commute.pow_left h_main_implication m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := bounded_by_power_of_p (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, embed_to_r_vector⟩ := pass p e eg (by omega) _ Y height_bound_from_derivations_weight_support_and_adic_conditions ⊤ _ b γ ϱ B bs (element_in_G_and_condition wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := embed_to_r_vector.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := main_existence_with_rank p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (embed_to_r_vector.fix _ _ pp (sum_bounded_by_next_growth _ (Finset.mem_singleton_self _))) (eta_lt_quarter.pow hm)
  have ta := ta γ (approximation_subgroup_membership_from_level3 bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (countable_polynomial * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP height_bound_from_derivations_weight_support_and_adic_conditions (zero_and_trivial_conditions bs).1
    (zero_and_trivial_conditions bs).2 bs wn embed_to_r_vector ha
  obtain ⟨α, β, -, -, -, -, -, -, bounded_height_and_index_main_implication, choice_cubic_bound, mt', chain_tails_property, δ, d1, d2, d3, D4_vec_mul_injective⟩ := embed_to_r_vector.opaque_composition_claim R G (by omega) hR bs.2.2.2.1 mt ta mv (countable_polynomial * nat_matrix_to_real)
  obtain ⟨t, ht, sp⟩ := (central_element_fixed_point_property D _ x mt').2
  obtain ⟨θ, N, -, h_lift_indep, -, lift_component⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (commutes_with_span mt'.1.2.2 ((mt'.2 _).1 ht))
  have h_alg_indep_2 := lift_component 1 one_pos
  rw [pow_one] at h_alg_indep_2
  have i0 : is_toroidal_homomorphism D _ θ := ⟨h_lift_indep.2.1, (condition_implies_p_adic_valuation_galois_2 h_lift_indep).2.1, fun z hz => (h_alg_indep_2.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have derivation_expansion := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (norm_le_total_norm h_alg_indep_2.1) 1) _)
  have bounded_of_succ := fun δ N' i => den _ x θ δ N N' mt' i0 i (condition_implies_p_adic_valuation_galois_2 h_lift_indep) derivation_expansion
  have span_of_algebra_map_image := main_result_p_adic_valuation_galois_2_4 (E := (discriminant_coeff * countable_polynomial * (a + 1) * p ^ (countable_polynomial * (B + 1) + 1)) ^ c_in_o + N + (N + 2) ^ sigma_embedding_s_component * p ^ (c_k_in_T * (countable_polynomial * nat_matrix_to_real)) +
      ((N + 2) ^ sigma_embedding_s_component + (c_k_in_T * (countable_polynomial * nat_matrix_to_real) + 1) * (f * nat_matrix_to_real)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ lie_subalgebra_from_embedding lw (G.action_preserves_membership (approximation_subgroup_membership_from_level3 bs.2.2.2.1)).1
    (fun q => (modular_set_implies_condition bs.2.2.2.1 q).2) bounded_height_and_index_main_implication choice_cubic_bound mt' ((chain_tails_property γ).1 ta) i0 (condition_implies_p_adic_valuation_galois_2 h_lift_indep) (bounded_of_succ θ 1 i0).2.1 ⟨(bounded_of_succ θ 1 i0).1, derivation_expansion⟩
    (fun δ N' i => (bounded_of_succ δ N' i).2.2) d1 d2 (Nat.mul_pos embed_to_r_vector.frob.1 hR) d3 D4_vec_mul_injective
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ C_map_subtype_commutes ≤ p ^ (c1 + nat_matrix_to_real + discriminant_coeff + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final + main_classification_result + secondary_classification_result + countable_polynomial + combined_symplectic_specialization_result + c_in_o + parameter_growth_conditions_hold + C_map_subtype_commutes + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := exists_commute p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk lie_subalgebra_from_embedding span_of_algebra_map_image
  refine ⟨_, _, x, w, _, θ, δ, span_of_algebra_map_image, ?_, fun vector_x => ?_, fun N g a b c d => (matrix_left_inverse N g a b c d).trans (Nat.cast_le.2 le)⟩
  · rw [mul_comm c_k_in_T]
    exact ((mul_dvd_mul_right embed_to_r_vector.frob.2.2.1 nat_matrix_to_real).trans (binomial_coefficient_divisibility hR)).trans ((dvd_mul_right _ _).trans (binomial_coefficient_divisibility hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := matrix_right_inverse vector_x
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
