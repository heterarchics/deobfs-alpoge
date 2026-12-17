import Proofs.p_adic_field_theta
import Proofs.padic_norm_computable_bound

namespace matrix_quadratic_forms_2

open Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.K

variable {L : field_structure_def} [NumberField L] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {a₀ : pair_of_rational_vectors (Fin g)}

omit [NumberField L] in
theorem padic_max_norm_attainment.torsion_bound_p_ne_3 (h : padic_max_norm_attainment ι X.θ a₀) (t : p ≠ 3) {a a' : pair_of_rational_vectors (Fin g)} {N : ℕ} (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ growth_condition_transcendence_degree_bounds_6 _) {κ : algebraic_closure_Q_galois_stabilizer_arithmetic} (k : ∀ b, ‖ι (theta_term_vanishing_ideal_cone_geometry 9 E X.θ a b - κ * theta_term_vanishing_ideal_cone_geometry 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ growth_condition_transcendence_degree_bounds_6 _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := integral_lattice_valuation.var_selector ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (epsilon_rational_value_norm_one (period_lattice_transport X.ex_mem_degree_sum) s).le⟩
  let ϑ (c : pair_of_rational_vectors (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have left_mult_conjugation : theta_function_axiomatization 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    theta_function_axiomatization.independence_descend (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.to_algebra_object.left_mult_conjugation 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : theta_non_degenerate 3 fun c => ρ (ϑ c) := fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : condition_P fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.ex_mem_degree_sum.ex, ring_automorphism_lifting.K.ex]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : pair_of_rational_vectors (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 9 → R,
      (∀ c b, theta_term_vanishing_ideal_cone_geometry 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b, theta_term_vanishing_ideal_cone_geometry 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (cross_term_matrix (project_to_tail b) (9 • c)) * ϑ (9 • c + project_to_tail b), fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [theta_term_vanishing_ideal_cone_geometry, hθ (9 • c + project_to_tail b), mul_left_comm, MulMemClass.coe_mul]⟩
  have of_target (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : group_action_lifting.T.weighted_homogeneous_polynomial_law_theta_function_analytic_lattice 3 (theta_term_vanishing_ideal_cone_geometry 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) := group_action_lifting.T.hilbert_inequality_degree_bound left_mult_conjugation (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (of_target b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := group_action_lifting.T.lattice_bilinear_pairing.rank_one_proportionality law (a := a) (a' := a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (of_target b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact group_action_lifting.T.hensel_lift_membership_theta_function_analytic_lattice left_mult_conjugation Nat.prime_three three supp prim (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem theta_scalar_multiple {τ : stabilizer_of_intermediate_field L} (f : phi_power_extension X.Φ τ (2 * 9 ^ 2)) {a a' : pair_of_rational_vectors (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ b, τ.1 (theta_term_vanishing_ideal_cone_geometry 9 E X.θ a b) = c * theta_term_vanishing_ideal_cone_geometry 9 E X.θ a' b := by
  have h := X.to_algebra_object.left_mult_conjugation 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, sum_problem_instance_parameters, u₃⟩ := decomposition_mod_N_sigma_decomposition_and_lattice X.to_algebra_object τ (N := 2 * 9 ^ 2 * m) (by positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ growth_condition_transcendence_degree_bounds_6 _ := divisor_preserves_torsion_sigma_decomposition_and_lattice (dvd_mul_left _ _) hm
  have w := group_action_lifting.T.lattice_bilinear_pairing.gaussian_sum_shift_formula_lattice_bilinear_pairing h nine a' (QuotientAddGroup.eq_iff_sub_mem.1 ((sum_problem_instance_parameters a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := antisymmetric_bilinear_lattice.smul_representative_mem nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := linear_map_decomposition_sigma_decomposition_and_lattice h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 _ := divisor_preserves_torsion_sigma_decomposition_and_lattice ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ growth_condition_transcendence_degree_bounds_6 _ := smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.affine_transform _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (E (cross_term_matrix (project_to_tail b) _)), ← y₃, ← h.add]
  congr 2
  simp only [antisymmetric_bilinear_lattice.bilinear_form_equals_definition, map_add, LinearMap.add_apply]
  linear_combination antisymmetric_bilinear_lattice.bilinear_form_antisymmetric_antisymmetric_bilinear_lattice y (9 • U a)

theorem padic_max_norm_attainment.phi_power_extension (h : padic_max_norm_attainment ι X.θ a₀) (t : p ≠ 3) {τ : stabilizer_of_intermediate_field L} (f : p_adic_power_condition ι 1 τ.1) (fx : phi_power_extension X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : phi_power_extension X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := theta_scalar_multiple fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2 (h.torsion_bound_p_ne_3 t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  have := f (theta_term_vanishing_ideal_cone_geometry 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, theta_term_vanishing_ideal_cone_geometry, map_mul, norm_mul, epsilon_rational_value_norm_one (period_lattice_transport X.ex_mem_degree_sum), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul, map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem filter_closed_under_mul_pow_three {τ : stabilizer_of_intermediate_field L} {A : ℕ} (hA : A ≠ 0) (h₁ : generic_point_structure.phi_power_extension X.Φ τ A)
    (h₂ : ∀ j, generic_point_structure.phi_power_extension X.Φ τ (3 ^ j)) (j : ℕ) : generic_point_structure.phi_power_extension X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := group_action_lifting.T.coprime_power_divisibility.index_var (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem place_approximation_exp_bound (t : p ≠ 3) (u : ∀ τ : stabilizer_of_intermediate_field L, p_adic_power_condition ι 1 τ.1 → ∀ j, generic_point_structure.phi_power_extension X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ growth_condition_transcendence_degree_bounds_6 _ ∧ padic_max_norm_attainment ι X.θ a₀ := by
  obtain ⟨a₀, z₀, max_valuation⟩ := (exponential_ring_homomorphism_preservation (X.to_algebra_object.left_mult_conjugation 3 (by decide)) ι).support_function_set (by decide)
    (padic_norm_of_coprime fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (multiplicative_function_from_gaussian X.ex_mem_degree_sum.sg (by decide) e X.ex_mem_degree_sum.coefficient_true_branch ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := existence_of_number_field_extension_sigma_decomposition_and_lattice X.to_algebra_object (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := integral_lattice_valuation.field_sum_sq_bound ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := padic_norm_roots_of_unity.padic_norm_property_padic_norm_roots_of_unity K p ι (X.θ a) fun σ hσ =>
        fixed_point_from_double_square X.to_algebra_object (g := project_x le σ) (m := N * 3 ^ j) (by positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact filter_closed_under_mul_pow_three (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (max_valuation 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end matrix_quadratic_forms_2
