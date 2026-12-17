import Proofs.polarization_lattice_membership
import Proofs.eigenform_lattice_structure
import Proofs.lattice_symplectic_form

namespace sigma_decomposition_and_lattice.J

open Matrix galois_stabilizer_arithmetic group_action_lifting group_action_lifting.T vanishing_ideal_cone_geometry ring_automorphism_lifting.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : intermediate_field_Q_galois_stabilizer_arithmetic}
  {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ}

theorem rational_scaling_to_lattice {a : V (Fin g)} (h : IsRat a) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ polarization_lattice g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, polarization_lattice_span.mem_implies_exists_l.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem existence_of_theta_function_with_periodicity (s : symmetric_positive_definite_imaginary Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ), symmetric_positive_definite_imaginary Ω' ∧
    structure_differentiable_at_zero Ω' 1 F ∧ (∀ l ∈ polarization_lattice g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧
    (∃ x, IsRat x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, compatible_map_predicate Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := existence_compatible_map_and_lattice s σ
  obtain ⟨a, a1, a2⟩ := rational_points_dense_complex_exponential_fundamentals.exists_mem_open (isOpen_ne_fun s.gaussians_is_gaussian.continuous_2
    (continuous_const (y := 0))) (Function.ne_iff.1 s.nonzero_complex_exponential_fundamentals)
  obtain ⟨m, m0, hm⟩ := rational_scaling_to_lattice a1
  have monomial_product_def_monomial_vanishing : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ polarization_lattice g → (k * n) • a ∈ polarization_lattice g := fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, primrec_snd_unpair⟩, witt_vector_generator_root_height_bounds_3_2⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (primrec_snd_unpair a (by rw [mul_comm]; exact monomial_product_def_monomial_vanishing _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (polarization_lattice_span.mem_implies_exists_l.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, bound_g_by_beta_J⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (nat_smul_inv_nat_smul_id_galois_lattice_decomposition (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (bound_g_by_beta_J c (monomial_product_def_monomial_vanishing n hm)) (witt_vector_generator_root_height_bounds_3_2 c hm))
  have e1 := (v3 ((4 * m) • c) (monomial_product_def_monomial_vanishing n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := sym_takes_integer_values (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, hi]
      push_cast
      ring), approximation_hypotheses_valuation_definitions.ex_zero, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have h_exists_14 : ∀ {a}, n • a ∈ polarization_lattice g → (n * (m * (4 * m))) • a ∈ polarization_lattice g := fun e => by
    rw [mul_comm]
    exact monomial_product_def_monomial_vanishing _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (h_exists_14 ha)).1, fun b hb =>
    (v3 a (h_exists_14 ha)).2 b (h_exists_14 hb)⟩⟩
  obtain ⟨l, exponential_size_bound, y, product_le_exponential, e⟩ := v2 x hx
  exact ⟨l, exponential_size_bound, _, nsmul_mem product_le_exponential (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem translation_action_is_scalar (s : symmetric_positive_definite_imaginary Ω) (p : ∀ l ∈ polarization_lattice g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : compatible_map_predicate Ω σ F n U) {b} (hb : b ∈ polarization_lattice g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ polarization_lattice g → alg_ev_map 1 b F x = ε * F x := by
  obtain ⟨u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := primrec_snd_unpair b hb
  obtain ⟨k, rfl⟩ := polarization_lattice_span.mem_implies_exists_l.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, a_le_t_minus_invR_times_J_with_Q, e⟩ := primrec_snd_unpair _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (nat_smul_inv_nat_smul_id_galois_lattice_decomposition hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.gaussian_shift_on_base k) a)
  rw [alg_ev_map, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul, (witt_vector_generator_root_height_bounds_3_2 a a3).1,
    (witt_vector_generator_root_height_bounds_3_2 _ (nsmul_mem a1 n)).2 a a3, (witt_vector_generator_root_height_bounds_3_2 _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have double_poly_map := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (energy_vector k) = β, U a = y, n • l₂ = l₃ at c1 m double_poly_map ⊢
  obtain ⟨i, hi⟩ := sym_takes_integer_values m a_le_t_minus_invR_times_J_with_Q
  obtain ⟨j, hj⟩ := sym_takes_integer_values m double_poly_map
  obtain ⟨o, ho⟩ := sym_takes_integer_values double_poly_map a_le_t_minus_invR_times_J_with_Q
  rw [alg_ev_map, add_add_add_comm, ← smul_add, p _ (add_mem a_le_t_minus_invR_times_J_with_Q double_poly_map), p _ a_le_t_minus_invR_times_J_with_Q, mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier, ← approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier]
  congr 1
  refine approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_add_right_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry,
    approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, hi, hj, ho, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry (a := l₃) (b := y)]
  push_cast
  ring

theorem existence_of_lattice_preserving_map (h : symmetric_positive_definite_imaginary Ω) (σ : RingAut ℂ) : ∃ Ω' F, symmetric_positive_definite_imaginary Ω' ∧ poly_degree_bound_structure Ω' (integer_lattice_vanishing_ideal_cone_geometry _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g), (∀ l ∈ integer_lattice_vanishing_ideal_cone_geometry _, U l ∈ integer_lattice_vanishing_ideal_cone_geometry _) ∧ ∀ a, N • a ∈ integer_lattice_vanishing_ideal_cone_geometry _ →
      σ (gaussian_lattice_product Ω (replace_form a)) = F (replace_form (U a)) ∧
        ∀ b, N • b ∈ integer_lattice_vanishing_ideal_cone_geometry _ → σ (ex (alternating_dot_product a b : ℚ)) = ex (alternating_dot_product (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, C0prime_lower_bound⟩, k⟩ := existence_of_theta_function_with_periodicity h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := rational_scaling_to_lattice x1
    refine ⟨alg_ev_map 1 (replace_form b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ := translation_action_is_scalar h p m0 hU (lattice_membership_iff_rational_lattice.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ C0prime_lower_bound]
    · refine Continuous.ext_on rational_points_dense_complex_exponential_fundamentals (h1.alg_ev_map s _).continuous_2 (h1.smul _).continuous_2
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := rational_scaling_to_lattice hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := translation_action_is_scalar h p (by positivity) hU (lattice_membership_iff_rational_lattice.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ C0prime_lower_bound]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, primrec_snd_unpair⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := real_linear_map_descends_to_rational u1
    have e : ∀ a b : pair_of_rational_vectors (Fin g), ((alternating_dot_product a b : ℚ) : ℂ) = (sym (replace_form a) (replace_form b) : ℝ) := fun a b => by
      simp [sym, alternating_dot_product, replace_form, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (primrec_snd_unpair _ (scalar_mul_lattice_membership_equiv.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1, (primrec_snd_unpair _ (scalar_mul_lattice_membership_equiv.2 ha)).2 _ (scalar_mul_lattice_membership_equiv.2 hb)]⟩⟩

theorem galois_representability_from_torsion_condition {c E θ} {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors (Fin g) ⧸ integer_lattice_vanishing_ideal_cone_geometry (Fin g))} (h : eigenform_compatibility_structure e Ω c E θ)
    (hc : c ≠ 0) (k : continuity_law_structure E θ Φ)
    (u : ∃ m, ∀ g : stabilizer_of_intermediate_field M, exists_large_prime_power_condition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    galois_representation_structure_sigma_decomposition_and_lattice E θ Φ := by
  refine ⟨fun r hr => theta_function_axiomatization.map_of_injective_2 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.sc_nnreal] using linear_form_preservation h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable algebraic_closure_Q_galois_stabilizer_arithmetic := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).trans (by simp))
  obtain ⟨σ, hσ⟩ := ring_hom_factors_through_galois e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, parametric_hypotheses_imply_cardinality_bound⟩ := existence_of_lattice_preserving_map h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [alg_ev_map, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (parametric_hypotheses_imply_cardinality_bound N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.sc_nnreal, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end sigma_decomposition_and_lattice.J
