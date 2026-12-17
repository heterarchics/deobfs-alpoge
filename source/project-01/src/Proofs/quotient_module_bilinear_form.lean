import Proofs.theta_series_modular_space
import Proofs.lattice_reindex_preservation
import Proofs.torsion_subgroup_card

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ} {a a' l t : pair_of_rational_vectors (Fin g)} {n : ℕ}

abbrev quotient_module_type (g : ℕ) : Type := pair_of_rational_vectors (Fin g) ⧸ growth_condition_transcendence_degree_bounds_6 (Fin g)

def perm_preserves_agreement_sets (σ : RingAut ℂ) (u : AddMonoid.End (quotient_module_type g)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ growth_condition_transcendence_degree_bounds_6 _ → row_op_closed_property u (2 * n) a a' → σ (F (replace_form a)) = F' (replace_form a')

def bilinear_form_automorphism_compatibility (σ : RingAut ℂ) (u : AddMonoid.End (quotient_module_type g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ growth_condition_transcendence_degree_bounds_6 _ → n • b ∈ growth_condition_transcendence_degree_bounds_6 _ → row_op_closed_property u (2 * n) a a' → row_op_closed_property u (2 * n) b b' →
    σ (ex (cross_term_matrix a b : ℚ)) = ex (cross_term_matrix a' b' : ℚ)

theorem row_op_closed_property.related_element_preserves_submodule_membership {u : AddMonoid.End (quotient_module_type g)} {m : ℕ} (h : row_op_closed_property u m a a') (m₀ : m ≠ 0)
    (ha : n • a ∈ growth_condition_transcendence_degree_bounds_6 _) : n • a' ∈ growth_condition_transcendence_degree_bounds_6 _ := by
  have k : ∀ x : pair_of_rational_vectors (Fin g), (n * m) • (((m : ℚ)⁻¹ • x : pair_of_rational_vectors (Fin g)) : quotient_module_type g) = (n • x : pair_of_rational_vectors (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem endomorphism_relation_total (u : AddMonoid.End (quotient_module_type g)) (n₀ : n ≠ 0) (a : pair_of_rational_vectors (Fin g)) : ∃ a', row_op_closed_property u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : pair_of_rational_vectors (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [row_op_closed_property, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem sym_equals_rational_pairing (a b : pair_of_rational_vectors (Fin g)) : ((sym (replace_form a) (replace_form b) : ℝ) : ℂ) = (cross_term_matrix a b : ℚ) := by
  simp [sym, cross_term_matrix, replace_form, dotProduct]

private theorem scalar_multiplication_commutes_with_embedding (a : pair_of_rational_vectors (Fin g)) : ((2 : ℕ) : ℝ) • replace_form a = replace_form (2 • a) := by
  ext <;> simp [replace_form]

private theorem bilinear_form_scalar_bilinearity (c d : ℕ) (a b : pair_of_rational_vectors (Fin g)) : cross_term_matrix (c • a) (d • b) = c * d * cross_term_matrix a b := by
  simp only [cross_term_matrix, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem cross_term_matrix_antisymmetry (a b : pair_of_rational_vectors (Fin g)) : cross_term_matrix a b = -cross_term_matrix b a := by
  simp [cross_term_matrix, dotProduct_comm]

private theorem ex_invariant_under_even_shift {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : ex x = ex y := by
  rw [h, Rat.cast_add, complex_exp_add_complex_exponential_fundamentals, show ((2 * z : ℚ) : ℂ) = 2 * z by push_cast; rfl, complex_exp_two_mul_integer, mul_one]

private theorem composition_rule (a b : pair_of_rational_vectors (Fin g)) (F : V (Fin g) → ℂ) :
    sqrt_eight_lambda_eta 1 (replace_form a) (sqrt_eight_lambda_eta 1 (replace_form b) F) = ex (cross_term_matrix b a : ℚ) • sqrt_eight_lambda_eta 1 (replace_form (a + b)) F := by
  rw [gaussian_shift_composition, generic_point_structure.additive_sigma_decomposition_and_lattice, sym_equals_rational_pairing, Complex.ofReal_one, one_mul]

private theorem double_scalar_fixes_F (h : generic_point_structure.poly_degree_bound_structure Ω (growth_condition_transcendence_degree_bounds_6 _) F) (hl : l ∈ growth_condition_transcendence_degree_bounds_6 _) : sqrt_eight_lambda_eta 1 (replace_form (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : sqrt_eight_lambda_eta 1 (replace_form l) (ε • F) = ε • sqrt_eight_lambda_eta 1 (replace_form l) F := funext fun _ => mul_left_comm _ _ _
  have z : cross_term_matrix l l = 0 := by linarith [cross_term_matrix_antisymmetry l l]
  rw [two_nsmul, ← one_smul ℂ (sqrt_eight_lambda_eta _ _ _), ← complex_exp_at_zero_equals_one, ← Rat.cast_zero, ← z, ← composition_rule, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem scaling_property (sym_implies : symmetric_positive_definite_imaginary Ω) (h : generic_point_structure.poly_degree_bound_structure Ω (growth_condition_transcendence_degree_bounds_6 _) F) (ht : 2 • t ∈ growth_condition_transcendence_degree_bounds_6 _) :
    is_periodic_function_matrix_quadratic_forms Ω (growth_condition_transcendence_degree_bounds_6 _) (2 ^ 2) fun x => sqrt_eight_lambda_eta 1 (replace_form t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.sqrt_eight_lambda_eta sym_implies (replace_form t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, cast_to_complex (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • cast_to_complex y := fun y => funext fun i => by simp [cast_to_complex]
    have p : affine_transform Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • affine_transform Ω x := by
      rw [affine_transform, affine_transform, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := integral_lattice_valuation.integral_pair_integer_invariant ht hl
    have : sqrt_eight_lambda_eta 1 (replace_form (2 • l)) (sqrt_eight_lambda_eta 1 (replace_form t) F) = sqrt_eight_lambda_eta 1 (replace_form t) F := by
      conv_rhs => rw [← double_scalar_fixes_F h hl]
      rw [composition_rule, composition_rule, add_comm, ex_invariant_under_even_shift s]
      have a := bilinear_form_scalar_bilinearity 2 1 t l
      have b := bilinear_form_scalar_bilinearity 1 2 t l
      rw [one_smul] at a b
      rw [cross_term_matrix_antisymmetry (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, smul_add, scalar_multiplication_commutes_with_embedding]
    congr 2
    rw [← scalar_multiplication_commutes_with_embedding]
    simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring

private theorem tendsto_bounded_family (U : ℕ → pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)) (hU : ∀ N, ∀ l ∈ growth_condition_transcendence_degree_bounds_6 _, U N l ∈ growth_condition_transcendence_degree_bounds_6 _) :
    ∃ u : AddMonoid.End (quotient_module_type g), ∀ n ≠ 0, ∀ a a', row_op_closed_property u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ growth_condition_transcendence_degree_bounds_6 _, a' = U N a + n • l := by
  let W (N) : quotient_module_type g →+ quotient_module_type g := QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : quotient_module_type g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (lattice_reindexing_linear_maps.finite_cover_structure.torsion_subgroup_finiteness_and_card_bound (g := g) m₀).1).1 (.of_forall fun N => ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm, map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h => (hu ((n : ℚ)⁻¹ • a : pair_of_rational_vectors (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), add_sub_cancel]

theorem ring_aut_extension_existence (sym_implies : symmetric_positive_definite_imaginary Ω) (σ : RingAut ℂ) : ∃ Ω' u, symmetric_positive_definite_imaginary Ω' ∧ bilinear_form_automorphism_compatibility σ u ∧ ∀ t, 2 • t ∈ growth_condition_transcendence_degree_bounds_6 _ →
    ∃ F', is_periodic_function_matrix_quadratic_forms Ω' (growth_condition_transcendence_degree_bounds_6 _) (2 ^ 2) F' ∧ perm_preserves_agreement_sets σ u (embed_option_sigma Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := lattice_reindexing_linear_maps.galois_descent_main_lattice_reindexing_linear_maps sym_implies σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := tendsto_bounded_family U keep
  have deep : ∀ a : pair_of_rational_vectors (Fin g), ∀ᶠ N : ℕ in hyperfilter ℕ, N.factorial • a ∈ growth_condition_transcendence_degree_bounds_6 _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ growth_condition_transcendence_degree_bounds_6 _ → l ∈ growth_condition_transcendence_degree_bounds_6 _ → ∃ z : ℤ, cross_term_matrix ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := integral_lattice_valuation.integral_pair_integer_invariant hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), bilinear_form_scalar_bilinearity, one_smul, ← one_smul ℕ l, bilinear_form_scalar_bilinearity, one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := integral_lattice_valuation.integral_pair_integer_invariant hl hm
    have w := bilinear_form_scalar_bilinearity (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine ex_invariant_under_even_shift (x - y + 2 * n * n * z) ?_
    rw [cross_term_matrix_antisymmetry] at hy
    simp only [antisymmetric_bilinear_lattice.bilinear_form_equals_definition, map_add, LinearMap.add_apply] at hx hy hz w ⊢
    push_cast at w ⊢
    rw [w, hx, hz]
    linear_combination -hy
  obtain ⟨t', p⟩ := endomorphism_relation_total u (n := 2 * 2) (by decide) t
  have form := scaling_property s sec (p.related_element_preserves_submodule_membership (by decide) ht)
  refine ⟨_, form, fun n n₀ a a' ha q => ?_⟩
  obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d', d''⟩ := (((hu _ (by decide) _ _ p).and
    (hu _ (by positivity) _ _ q)).and ((deep t).and ((deep (2 • a)).and (deep (2 • a + t))))).exists
  obtain ⟨x, hx⟩ := int N ht hl
  obtain ⟨y, hy⟩ := int N ha hm
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (replace_form (U N a))
  rw [sqrt_eight_lambda_eta, sym_equals_rational_pairing, hy, show ex (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg ex (by push_cast; ring)).trans (complex_exp_two_mul_integer (4 * y)), one_mul, ← generic_point_structure.additive_sigma_decomposition_and_lattice] at shift
  have move := composition_rule (U N t) ((2 * 2) • l) F
  rw [ex_invariant_under_even_shift (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, complex_exp_at_zero_equals_one, one_smul, mul_smul,
    double_scalar_fixes_F sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, embed_option_sigma, scalar_multiplication_commutes_with_embedding, scalar_multiplication_commutes_with_embedding, sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, sym_equals_rational_pairing, sym_equals_rational_pairing, Complex.ofReal_one, one_mul, one_mul,
    ← generic_point_structure.additive_sigma_decomposition_and_lattice, ← generic_point_structure.additive_sigma_decomposition_and_lattice, map_mul, (hU N t d).2 _ d', (hU N _ d'').1, map_add, map_nsmul]

end matrix_quadratic_forms_2
