import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.lattice_map_compatibility
import Proofs.polarization_lattice_membership
import Proofs.gauss_sum_lattice
import Proofs.modular_form_isogeny_bound

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

theorem exp_int_pow (t : ℂ) (k : ℤ) : ex t ^ k = ex (k * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem ring_aut_rational_exponent {σ : RingAut ℂ} {n : ℕ} (z : n ≠ 0) {k k' : ℤ} (h : σ (ex (k / n)) = ex (k' / n))
    {t : ℚ} {s : ℤ} (e : n * t = s) : σ (ex (k * t : ℚ)) = ex (k' * t : ℚ) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have e' : (t : ℂ) = s / n := by
    rw [eq_div_iff n0, mul_comm]
    exact_mod_cast e
  have := congrArg (· ^ s) h
  simp only [← map_zpow₀, exp_int_pow] at this
  push_cast
  rw [e', mul_div_left_comm, this, mul_div_left_comm]

theorem ring_aut_exp_root_of_unity (σ : RingAut ℂ) {n : ℕ} (z : n ≠ 0) : ∃ k : ℤ, σ (ex ((1 : ℤ) / n)) = ex (k / n) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have := NeZero.mk (mul_ne_zero two_ne_zero z)
  have p : IsPrimitiveRoot (ex ((1 : ℤ) / n)) (2 * n) := by
    convert Complex.isPrimitiveRoot_exp _ (mul_ne_zero two_ne_zero z) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  obtain ⟨i, -, e⟩ := p.eq_pow_of_pow_eq_one (ξ := σ (ex ((1 : ℤ) / n))) (by
    rw [← map_pow, p.pow_eq_one, map_one])
  refine ⟨i, ?_⟩
  rw [← e, ← zpow_natCast, exp_int_pow]
  congr 1
  push_cast
  ring

theorem exp_eq_implies_congruence {n : ℕ} (z : n ≠ 0) {k : ℤ} (h : ex (k / n) = ex (1 / n)) :
    ∃ t : ℤ, k = 1 + (2 * n : ℕ) * t := by
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  have n1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  obtain ⟨t, e⟩ := ex_eq_one_implies_integer_complex_exponential_fundamentals (r := (k - 1) / (2 * n)) (mul_right_cancel₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero (1 / n)) (by
    rw [← approximation_hypotheses_valuation_definitions.ex_additive_law, one_mul, ← h]
    congr 1
    push_cast
    field_simp
    ring))
  refine ⟨t, Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [← e]
  field_simp
  ring

theorem automorphism_lattice_scaling (z : r ≠ 0) (s : symmetric_positive_definite_imaginary Ω) (s' : symmetric_positive_definite_imaginary Ω') {σ : RingAut ℂ} {k : ℤ} {c c' : ℂ}
    (h : σ (ex (k / (r ^ 2 : ℕ))) = ex ((1 : ℤ) / (r ^ 2 : ℕ)))
    (e : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r, relation_data_fast_growing_bounds_algebraic Ω' (replace_form (project_to_tail b)) = c' * σ (relation_data_fast_growing_bounds_algebraic Ω (replace_form (prod_map_scalar_id k (project_to_tail b))) / c))
    {a : pair_of_rational_vectors (Fin g)} (ha : r • a ∈ growth_condition_transcendence_degree_bounds_6 _) : relation_data_fast_growing_bounds_algebraic Ω' (replace_form a) = c' * σ (relation_data_fast_growing_bounds_algebraic Ω (replace_form (prod_map_scalar_id k a)) / c) := by
  obtain ⟨b, hb⟩ := exists_representative_mod_lattice z ha
  obtain ⟨l, rfl⟩ : ∃ l, a = project_to_tail b + l := ⟨a - project_to_tail b, by abel⟩
  rw [add_sub_cancel_left] at hb
  have p := (linear_form_preservation s one_ne_zero).affine_transform (prod_map_scalar_id k (project_to_tail b)) _ (shift_preserves_lattice_analytic_bounds_quadratic_forms k hb)
  have p' := (linear_form_preservation s' one_ne_zero).affine_transform (project_to_tail b) _ hb
  beta_reduce at p p'
  obtain ⟨x, hx⟩ := product_bilinear_form_integer (n := r) (smul_lift_in_lattice z b) (nsmul_mem hb r)
  obtain ⟨-, y, -, hy⟩ := integral_lattice_valuation.integral_pair_integer_invariant hb hb
  have := ring_aut_rational_exponent (pow_ne_zero 2 z) h (t := l.1 ⬝ᵥ l.2 + cross_term_matrix (project_to_tail b) l) (s := r ^ 2 * y + x) (by
    push_cast
    rw [← hx, hy]
    ring)
  rw [map_add, p, p', e, mul_div_assoc, map_mul, shift_bilinear_form_scaling, show (prod_map_scalar_id k l).1 ⬝ᵥ (prod_map_scalar_id k l).2 =
    k * l.1 ⬝ᵥ l.2 by simp [prod_map_scalar_id], ← mul_add, this, Int.cast_one, one_mul, mul_left_comm]

theorem computable_lattice_bound (H : ∃ D : ℕ → ℕ, ∀ (g r : ℕ) (e : ℂ →+* ℂ) (ζ : ℂ),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ, bounded_matrix_structure (y · ≠ 0) →
      bezout_coprime_data ζ (D (g + r)) ⊤ y → dynamical_system_structure e y) :
    ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), symmetric_positive_definite_imaginary Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (R g), σ (relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b)) / c) = relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, group_action_lifting.commutes_with_family (fun t : ℚ => ex t) (fun a => relation_data_fast_growing_bounds_algebraic Ω (replace_form a) / c) σ N U ∧
        ∀ l ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 (Fin g), ∃ l' ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 (Fin g), U l = l + 32 • l' := by
  obtain ⟨D, H⟩ := H
  obtain ⟨Φ, ⟨c₁, -, c₃⟩, tor⟩ := divisibility_constraints_full.H.uniform_boundedness_result
  refine ⟨fun g => 32 * Φ g, Primrec.nat_mul.to_comp.comp (Computable.const 32) c₁, fun g => ?_⟩
  have cross_ratio_field : 32 * Φ g ≠ 0 := by have := c₃ g; omega
  refine ⟨cross_ratio_field, ⟨4 * Φ g, by ring⟩, fun Ω c σ s c0 h₁ h₂ N theta_nonvanishing_bound => ?_⟩
  replace tor := fun Ω' s' => tor g _ (Fin g) Ω' Ω (by simp) cross_ratio_field (dvd_mul_left _ _) s' s
  beta_reduce at h₁ h₂
  generalize Φ g = f at *
  obtain ⟨R, hR⟩ : ∃ R, R = 32 * f := ⟨_, rfl⟩
  rw [← hR] at cross_ratio_field h₁ h₂ tor
  have poly_f : R * N ≠ 0 := mul_ne_zero cross_ratio_field theta_nonvanishing_bound
  have up : ∀ {m n : ℕ} {a : pair_of_rational_vectors (Fin g)}, m ∣ n → m • a ∈ growth_condition_transcendence_degree_bounds_6 _ → n • a ∈ growth_condition_transcendence_degree_bounds_6 _ := fun ⟨x, hx⟩ ha => by
    rw [hx, mul_comm, mul_smul]
    exact nsmul_mem ha _
  obtain ⟨k, hk⟩ := ring_aut_exp_root_of_unity σ (pow_ne_zero 2 poly_f)
  obtain ⟨k', hk'⟩ := ring_aut_exp_root_of_unity σ.symm (pow_ne_zero 2 poly_f)
  rw [RingEquiv.symm_apply_eq, eq_comm] at hk'
  have q0 : (R : ℚ) ≠ 0 := Nat.cast_ne_zero.2 cross_ratio_field
  have field_extension_valuation_closure : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 theta_nonvanishing_bound
  obtain ⟨t, ht⟩ := exp_eq_implies_congruence (pow_ne_zero 2 cross_ratio_field) (k := k) (by
    have := ring_aut_rational_exponent (pow_ne_zero 2 poly_f) hk (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, h₁, mul_one_div] at this
    exact this.symm)
  obtain ⟨t', ht'⟩ := exp_eq_implies_congruence (pow_ne_zero 2 cross_ratio_field) (k := k') (by
    have := ring_aut_rational_exponent (pow_ne_zero 2 poly_f) hk' (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, mul_one_div] at this
    exact σ.injective (this.trans h₁.symm))
  obtain ⟨t'', ht''⟩ := exp_eq_implies_congruence (pow_ne_zero 2 poly_f) (k := k' * k) (by
    have := ring_aut_rational_exponent (pow_ne_zero 2 poly_f) hk (t := k' / (R * N) ^ 2) (s := k') (by push_cast; field_simp)
    push_cast at this hk' ⊢
    rw [one_mul, hk'] at this
    rw [this]
    congr 1
    ring)
  obtain ⟨c', Ω', h_obtained_3, s', e⟩ := H g (R * N) σ (ex (k' / (R * N : ℕ) ^ 2)) (by simpa using hk')
    ⟨4 * f * N, by rw [hR]; ring⟩ poly_f _ (fun b => (nonvanishing_theta_even_modulus ⟨16 * f * N, by rw [hR]; ring⟩ poly_f s (k := k')
      (t := R ^ 2 * t') (by rw [ht']; push_cast; ring) b).imp fun b' m => ⟨m.1, div_ne_zero m.2 c0⟩)
    (gauss_sum_divergence_bound poly_f s k' c _)
  replace e := fun a => automorphism_lattice_scaling poly_f s s' hk' e (a := a)
  have d1 : ∀ a : pair_of_rational_vectors (Fin g), prod_map_scalar_id 1 a = a := fun a => by simp [prod_map_scalar_id]
  have e₁ : ∀ a, R • a ∈ growth_condition_transcendence_degree_bounds_6 _ → relation_data_fast_growing_bounds_algebraic Ω' (replace_form a) = c' / c * relation_data_fast_growing_bounds_algebraic Ω (replace_form a) := fun a ha => by
    have := automorphism_lattice_scaling cross_ratio_field s s (σ := σ) (k := 1) (c := c) (c' := c) (by simpa using h₁)
      (fun b => by rw [d1, h₂, mul_div_cancel₀ _ c0]) ha
    rw [d1] at this
    rw [e a (up (dvd_mul_right _ _) ha), group_action_lifting.T.weight_invariant_under_lattice_map s cross_ratio_field (fun _ => shift_minus_identity_in_lattice ht') ha]
    nth_rw 2 [this]
    field_simp
  obtain ⟨T, u, real_span_lie, one⟩ := tor Ω' s' fun b => ⟨c' / c, funext fun b' => by
    have : ((2 : ℕ) : ℝ) • scaled_y0 b + scaled_y0 b' = replace_form (2 • project_to_tail b + project_to_tail b') := by
      ext i <;> simp [replace_form, scaled_y0, project_to_tail]
    simp only [ring_automorphism_lifting.K.to_int_finsupp, sqrt_eight_lambda_eta, this, Pi.smul_apply, smul_eq_mul]
    rw [e₁, mul_left_comm]
    rw [smul_add, smul_comm]
    exact add_mem (nsmul_mem (smul_lift_in_lattice cross_ratio_field b) 2) (up ⟨16 * f, by rw [hR]; ring⟩ (smul_lift_in_lattice two_ne_zero b'))⟩
  obtain ⟨d, d0, hd, -⟩ := s'.val_add_lattice s T u real_span_lie.affine_transform real_span_lie.sym fun l => (one l).elim fun l' x =>
    ⟨(16 * f : ℤ) • l', by rw [x, approximation_hypotheses_valuation_definitions.embed_int_smul, smul_smul, hR]; congr 2; push_cast; ring⟩
  obtain ⟨U, v₁, v₂⟩ := group_action_lifting.T.real_linear_map_descends_to_rational (U := T) fun x hx => by
    obtain ⟨l, rfl⟩ := group_action_lifting.T.mem_lattice_iff_exists_index.1 hx
    exact group_action_lifting.T.mem_lattice_iff_exists_index.2 (by simpa using real_span_lie.int l)
  have v₃ : ∀ l ∈ growth_condition_transcendence_degree_bounds_6 _, ∃ l' ∈ growth_condition_transcendence_degree_bounds_6 _, U l = l + 32 • l' := fun l hl => by
    obtain ⟨x, hx⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 hl
    obtain ⟨y, hy⟩ := one x
    refine ⟨_, integral_lattice_valuation.membership_via_pair_embedding.2 ⟨(f : ℤ) • y, rfl⟩, integral_lattice_valuation.injective_integral_lattice_valuation ?_⟩
    rw [v₁, hx, hy, ← hx, hR]
    ext i <;> simp [replace_form, lattice_span] <;> ring
  obtain ⟨a₀, a₁, a₂⟩ := exists_shift_nonvanishing_theta s 0
  rw [zero_add] at a₂
  have commutator_N_d : d * c' = c := by
    have := group_action_lifting.T.weight_invariant_under_lattice_map s two_ne_zero (U := U) (fun a ha => by
      obtain ⟨l, l₁, l₂⟩ := v₃ _ ha
      rw [map_nsmul] at l₂
      convert nsmul_mem l₁ 4 using 1
      linear_combination (norm := module) (8 : ℚ)⁻¹ • l₂) a₁
    rw [v₁, hd, e₁ _ (up ⟨16 * f, by rw [hR]; ring⟩ a₁), ← mul_assoc, mul_eq_right₀ a₂] at this
    field_simp at this
    exact this
  have h_sym_replace : ∀ a b : pair_of_rational_vectors (Fin g), sym (replace_form a) (replace_form b) = (cross_term_matrix a b : ℚ) := fun a b => by
    simp [sym, cross_term_matrix, replace_form, dotProduct]
  refine ⟨U ∘ₗ prod_map_scalar_id k, ⟨fun l hl => v₂ _ (shift_preserves_lattice_analytic_bounds_quadratic_forms k hl), fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun l hl => ?_⟩
  · have ha' := up (dvd_mul_left N R) ha
    have := e (prod_map_scalar_id k a) (by rw [← map_nsmul]; exact shift_preserves_lattice_analytic_bounds_quadratic_forms k ha')
    rw [show prod_map_scalar_id k' (prod_map_scalar_id k a) = prod_map_scalar_id (k' * k) a by simp [prod_map_scalar_id, smul_smul, mul_comm],
      group_action_lifting.T.weight_invariant_under_lattice_map s poly_f (fun _ => shift_minus_identity_in_lattice ht'') ha'] at this
    beta_reduce
    rw [LinearMap.comp_apply, v₁, hd, this, ← mul_assoc, commutator_N_d, mul_div_cancel_left₀ _ c0]
  · obtain ⟨x, hx⟩ := product_bilinear_form_integer ha hb
    have := ring_aut_rational_exponent (pow_ne_zero 2 poly_f) hk (t := cross_term_matrix a b) (s := R ^ 2 * x) (by
      push_cast
      rw [← hx]
      ring)
    rw [Int.cast_one, one_mul, ← shift_bilinear_form_scaling] at this
    refine this.trans (congrArg (fun t : ℚ => ex t) (Rat.cast_injective (α := ℝ) ?_))
    rw [← h_sym_replace, ← h_sym_replace, LinearMap.comp_apply, LinearMap.comp_apply, v₁, v₁, real_span_lie.sym]
  · obtain ⟨x, x₁, x₂⟩ := v₃ _ (shift_preserves_lattice_analytic_bounds_quadratic_forms k hl)
    have := shift_minus_identity_in_lattice (k := k) (n := 32) (t := 2 * R * f * t) (a := (32 : ℚ)⁻¹ • l)
      (by rw [ht, hR]; push_cast; ring) (by convert hl using 1; module)
    refine ⟨_, add_mem x₁ this, ?_⟩
    rw [LinearMap.comp_apply, x₂, map_smul]
    module

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
