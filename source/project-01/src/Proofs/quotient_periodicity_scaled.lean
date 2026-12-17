import Proofs.theta_series_modular_space
import Proofs.symmetric_form_smul
import Proofs.empty_2

namespace matrix_quadratic_forms_2.abelian_variety_data

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure group_action_lifting.T

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : abelian_variety_data g k C Γ)

private theorem periodic_function_kernel_bound {F : V (Fin g) → ℂ} (h : X.is_theta_compatible F) :
    is_periodic_function_matrix_quadratic_forms X.Ω (X.map.comp (lattice_to_real_span_hom g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, affine_transform⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, real_to_complex_smul, omega_form_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (affine_transform _ hl) (16 • a), sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, smul_add, sym_smul_left_matrix_quadratic_forms, sym_smul_right_matrix_quadratic_forms]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure quotient_structure_theta_galois_modular_2 (Y : shimura_data_matrix_quadratic_forms g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (replace_form a) = 0
  action_equiv_iff : ∀ σ (a a' : pair_of_rational_vectors (Fin g)), Y.action σ a = a' ↔ X.action σ (X.map (replace_form a)) = X.map (replace_form a')

theorem torsion_element_lifts_theta_galois_modular_2 {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, replace_form a = x :=
  torsion_free_lattice_embedding n₀ (mem_lattice_iff_exists_index.2 (X.integral _ h))

theorem quotient_exists_theta_galois_modular_2 : ∃ Y, X.quotient_structure_theta_galois_modular_2 Y := by
  let π := X.map.comp (lattice_to_real_span_hom g)
  have up (l) (hl : l ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) : ∃ n : ℕ, n ≠ 0 ∧ X.map (n • replace_form a) = 0 ∧ X.map (n • replace_form b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨n, n₀, hn⟩ := integral_lattice_valuation.norm_le_one_clears_denominator b
    have e {c} {m : ℕ} (h : m • c ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) : X.map ((k * m) • replace_form c) = 0 := by
      rw [← up _ h, ← mul_smul, map_nsmul, map_nsmul]
      rfl
    exact ⟨k * m * n, by simp [X.ne_zero, m₀, n₀], map_smul_divisibility (e hm) (dvd_mul_right _ _),
      map_smul_divisibility (e hn) ⟨m, by ring⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {y} (h : n • y = 0) : ∃ a, y = π a := by
    obtain ⟨x, rfl⟩ := X.surjective y
    obtain ⟨a, rfl⟩ := X.torsion_element_lifts_theta_galois_modular_2 n₀ ((map_nsmul _ _ _).trans h)
    exact ⟨a, rfl⟩
  have image (σ a) : ∃ a', X.action σ (π a) = π a' := (order a a).elim fun n h =>
    rat h.1 (by rw [← map_nsmul, ← map_zero (X.action σ), ← h.2.1, map_nsmul X.map]; rfl)
  obtain ⟨Φ, hΦ⟩ := lattice_reindexing_linear_maps.finite_cover_structure.lift_galois_action_to_quotient ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action) (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : pair_of_rational_vectors (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have existence_of_bilinear_forms {σ n a a'} (h : row_op_closed_property (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • replace_form a)) = X.map ((n : ℝ)⁻¹ • replace_form a') := by
    simpa [π, lattice_to_real_span_hom, eval_smul_rat] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.symm_implies, X.ne_zero, fun a h => integral_lattice_valuation.integral_iff_image_in_lattice.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := existence_of_bilinear_forms h
    replace h' := existence_of_bilinear_forms h'
    rw [← scalar_cancel_natural n₀ (replace_form a), ← mul_smul] at ha
    rw [← scalar_cancel_natural n₀ (replace_form b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← sym_eq_inner_product, ← sym_eq_inner_product, ← scalar_cancel_natural n₀ (replace_form a),
      ← scalar_cancel_natural n₀ (replace_form b), ← scalar_cancel_natural n₀ (replace_form a'), ← scalar_cancel_natural n₀ (replace_form b')]
    generalize (_ : ℝ) • replace_form a = x, (_ : ℝ) • replace_form b = y, (_ : ℝ) • replace_form a' = x', (_ : ℝ) • replace_form b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) : X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := sym_integer_valued (show X.map (U x - x') = 0 by rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((map_smul_equiv_under_action (hU y hb).1 _).2 hb)
    obtain ⟨v, ratio_le_sum_cross⟩ := sym_integer_valued ((map_smul_equiv_under_action h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, approximation_hypotheses_valuation_definitions.sym_add_right_theta_exponential_symmetry, sym_smul_left_matrix_quadratic_forms, sym_smul_right_matrix_quadratic_forms] at e hu ratio_le_sum_cross ⊢
    refine ((congrArg (fun t => σ.1 (ex t)) (by push_cast; ring)).trans e).trans (approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu, ← ratio_le_sum_cross]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.equivariant_predicate_existence σ 0
    refine ⟨16, by norm_num, _, fun z => ?_, _, X.periodic_function_kernel_bound (satisfies_predicate 0), X.periodic_function_kernel_bound hF, fun a => ?_⟩
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 (X.symm_implies.vector_x_one_ne_zero (m := 2) (by decide) (by decide) 0)
      have e : scaled_y0 (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k)) = 0 := by ext <;> simp [scaled_y0]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • scaled_y0 b)
      rw [scalar_cancel_natural (by norm_num), sigma_eval_def, e, if_pos (show integer_symplectic_pairing _ _ from fun l _ => ⟨0, by simp [sym]⟩),
        approximation_hypotheses_valuation_definitions.one_zero_id] at this
      exact hb (by simp [ring_automorphism_lifting.K.to_int_finsupp, sqrt_eight_lambda_eta, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, scalar_cancel_natural N₀] using c N _ _ N₀ (by rwa [sq, mul_smul, scalar_cancel_natural N₀]) (existence_of_bilinear_forms h)

noncomputable def loc_scale {t : ℕ} (t₀ : t ≠ 0) : abelian_variety_data g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  symm_implies := X.symm_implies
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (scalar_cancel_natural t₀ a)⟩
  integral a h := X.integral a (by rw [← scalar_cancel_natural t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (scalar_cancel_natural t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← scalar_cancel_natural t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U => Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)), (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : shimura_data_matrix_quadratic_forms g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.quotient_structure_theta_galois_modular_2 Y)
include h

theorem quotient_structure_theta_galois_modular_2.periodicity_equivalence_scaled {F : V (Fin g) → ℂ} : is_periodic_function_matrix_quadratic_forms Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.loc_scale t₀).is_theta_compatible F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : sqrt_eight_lambda_eta ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      sqrt_eight_lambda_eta 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry]
    congr 2
    push_cast
    ring
  rw [is_periodic_function_matrix_quadratic_forms, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using growth_bound_scaling (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (scalar_cancel_natural t₀ _))).trans ((h.mem_iff l).1 hl))) _)⟩
  · have := growth_bound_scaling k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a => congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.torsion_element_lifts_theta_galois_modular_2 one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : replace_form b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← scalar_cancel_natural t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem quotient_structure_theta_galois_modular_2.spanning_property_scaled {ι : Type} {ψ : ι → V (Fin g) → ℂ}
    (form : ∀ i, is_periodic_function_matrix_quadratic_forms Y.Ω Y.lattice ((16 * t) ^ 2) (ψ i))
    (finite_rank_spanning_set : ∀ F, is_periodic_function_matrix_quadratic_forms Y.Ω Y.lattice ((16 * t) ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ))
    (fixed : ∀ σ i, conjugation_compatibility_matrix_quadratic_forms σ.1 (Y.action σ) (ψ i) (ψ i)) :
    (X.loc_scale t₀).theta_span_condition_theta_galois_modular fun i a => ψ i (((16 * t : ℕ) : ℝ)⁻¹ • a) := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (h.periodicity_equivalence_scaled t₀).1 (by simpa only [inv_smul_smul₀ s₀] using form i),
    fun σ i n a a' n₀ ha e => ?_, fun b => ?_⟩
  · have ha' := (map_smul_equiv_under_action e _).2 ha
    obtain ⟨x, hx⟩ := X.torsion_element_lifts_theta_galois_modular_2 (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha)
    obtain ⟨x', hx'⟩ := X.torsion_element_lifts_theta_galois_modular_2 (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha')
    have value {a : V (Fin g)} {x} (hx : replace_form x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = replace_form (n • x) := by
      rw [eval_smul_nat, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, eval_smul_nat, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : row_op_closed_property (Y.action σ) n (n • x) (n • x') := by
      rw [row_op_closed_property, smul_comm, smul_comm _ n, smul_inv_smul_2 n₀, smul_inv_smul_2 n₀, h.action_equiv_iff, hx, hx']
      exact e
    obtain ⟨y, hy⟩ := Y.exists_equiv_data σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.torsion_bound_p_ne_3 (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.pairing_is_integer_on_lattice_matrix_quadratic_forms hl (move.approx_scalar_transfer n₀ mem)
    beta_reduce
    rw [value hx, value hx', shimura_data_matrix_quadratic_forms.equivariance_from_automorphic (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (replace_form (n • x')), sqrt_eight_lambda_eta, eval_additive_on_positive_definite_manifold, sym_via_eval, pairing_smul_left_nat, ← pairing_smul_right_nat, hz,
      approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), approximation_hypotheses_valuation_definitions.ex_zero, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (finite_rank_spanning_set _ ((h.periodicity_equivalence_scaled t₀).2 (satisfies_predicate b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.loc_scale t₀).sigma_eval_def b) ▸ this

end matrix_quadratic_forms_2.abelian_variety_data
