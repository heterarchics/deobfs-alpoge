import Proofs.function_approximation_order

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem diophantine_eighth_power_identity {B : Type} [CommRing B] (m e f v s t : B) (h : 2 = m ^ 4 * (e * f) ^ 8) : ∃ w,
    (v * (1 + t) + e * s) ^ 8 + (e * f) ^ 8 * (v * (1 + t) + e * s) ^ 4 =
      e ^ 8 * (s ^ 8 + f ^ 8 * v ^ 4 * (1 + m ^ 4 * v ^ 4) * t ^ 4) + v ^ 8 * t ^ 8 + (v ^ 8 + (e * f) ^ 8 * v ^ 4) +
        e ^ 8 * (e * f * w) := by
  obtain ⟨r1, h1⟩ := binomial_eighth_power_mod_two (v * (1 + t)) (e * s)
  obtain ⟨r2, h2⟩ := binomial_eighth_power_mod_four v (v * t)
  obtain ⟨real_inequality_convexity, zmod4_eval_ring_hom, h3⟩ : ∃ real_inequality_convexity zmod4_eval_ring_hom, (v * (1 + t) + e * s) ^ 4 = v ^ 4 * t ^ 4 + v ^ 4 + e * real_inequality_convexity + 2 * zmod4_eval_ring_hom :=
    ⟨s * (2 * v * (1 + t) + e * s) * ((v * (1 + t) + e * s) ^ 2 + (v * (1 + t)) ^ 2),
      v ^ 4 * (2 * t + 3 * t ^ 2 + 2 * t ^ 3), by ring⟩
  exact ⟨m ^ 4 * f ^ 7 * s * r1 + m ^ 8 * f ^ 8 * (e * f) ^ 7 * r2 + m ^ 4 * f ^ 8 * (e * f) ^ 7 * zmod4_eval_ring_hom + f ^ 7 * real_inequality_convexity, by
    linear_combination h1 + h2 + (e * f) ^ 8 * h3 +
      (e * s * r1 + v ^ 8 * t ^ 4 + (2 + m ^ 4 * (e * f) ^ 8) * r2 + (e * f) ^ 8 * zmod4_eval_ring_hom) * h⟩

theorem valuation_structure_valuation_derivation_core.one_2 {κ : Type} [Field κ] {G : valuation_structure_valuation_derivation_core κ} {t e f c n k₀ s d y y' u u' : κ} (ht : t ∉ G.C) (hf : f ∈ G.C)
    (hc : c ∈ G.C) (hn : n ∈ G.C) (hk₀ : k₀ ∈ G.C) (hs : G.H t 1 s) (hy : G.H t 3 y) (hy' : G.H t 3 y')
    (hu : G.H t 3 u) (hu' : G.H t 3 u') (eval_shifted : e * f = 0) (exists_z_n_satisfying_condition : d ^ 2 = (c ^ 2 * (1 + t) + e * s) * (1 + t))
    (e1 : (s * (1 + t) + f * d * (t + n * (1 + t))) ^ 4 * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * y + y')
    (e2 : (s ^ 8 + k₀ * t ^ 4) * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * u + u') :
    ∃ k ∈ G.C, ∃ k' ∈ G.C, (s + f * c * (t + n * (1 + t))) ^ 4 = k * t * (t + (n + n ^ 2) * (1 + t) ^ 2) + k' * (1 + t) ^ 4 ∧
      y = k * (1 + (n + n ^ 2) ^ 2 * t ^ 2) + k' * t * (t + (n + n ^ 2) * (1 + t) ^ 2) ∧
      k₀ = k ^ 2 ∧ k ^ 2 * (n + n ^ 2) ^ 3 = 0 := by
  have two := G.two
  have ratio_bilinear_derivation_difference : f * d = f * c * (1 + t) := G.sq_eq_sq_implies_eq_quartic_decomposition_identities (by linear_combination f ^ 2 * exists_z_n_satisfying_condition + f * s * (1 + t) * eval_shifted)
  rw [show (t + n * (1 + t)) * (1 + n * (1 + t)) = t + (n + n ^ 2) * (1 + t) ^ 2 by ring] at e1 e2
  have hm : n + n ^ 2 ∈ G.C := add_mem hn (pow_mem hn 2)
  generalize n + n ^ 2 = m at *
  obtain ⟨k, hk, k', hk', bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication⟩ := valuation_structure_valuation_derivation_core.parameter_q_positive (x := (s + f * c * (t + n * (1 + t))) ^ 4) ht hm (by hh) hy hy'
    (by rw [← e1, ratio_bilinear_derivation_difference]; ring)
  refine ⟨k, hk, k', hk', bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, ?_⟩
  obtain ⟨a, ha, b, hb, nonzero_weight_existence_main_implication_chains_2⟩ : ∃ a ∈ G.C, ∃ b ∈ G.C, s ^ 4 = k * t * (t + m * (1 + t) ^ 2) + a * t ^ 4 + b :=
    ⟨k' + (f * c * (1 + n)) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) (add_mem (one_mem _) hn)) 4),
      k' + (f * c * n) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) hn) 4), by c2 two, bounded_rational_projection_from_linear_map⟩
  have hw : k ^ 2 * (m + m ^ 3) + k₀ * m ∈ G.C :=
    add_mem (mul_mem (pow_mem hk 2) (add_mem hm (pow_mem hm 3))) (mul_mem hk₀ hm)
  obtain ⟨g23_has_valuation_one, product_le_exponential, -⟩ := valuation_structure_valuation_derivation_core.ite_one_zero ht hw (add_mem (pow_mem hk 2) hk₀) hw (valuation_structure_valuation_derivation_core.height_2_forces_zero
    (y := u + a ^ 2 * t * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 + m ^ 3 * t))
    (y' := u' + b ^ 2 * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 * t ^ 3 + m ^ 3 * t ^ 2)) ht (by hh) (by hh) (by hh)
    (by rw [show s ^ 8 = (s ^ 4) ^ 2 by ring, nonzero_weight_existence_main_implication_chains_2] at e2; c2 two, e2))
  exact ⟨by c2 two, product_le_exponential, by c2 two, g23_has_valuation_one + m * product_le_exponential⟩
theorem valuation_structure_valuation_derivation_core.valuation_of_shifted_quadratic {κ : Type} [Field κ] {G : valuation_structure_valuation_derivation_core κ} {t m : κ} (hm : m ∈ G.C) (d : G.D) (h : G.v d (1 + t) < 1) :
    G.v d (t * (t + m * (1 + t) ^ 2)) = 1 := by
  have h1 : G.v d t ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one (G.v d)).le
  rw [show t * (t + m * (1 + t) ^ 2) = 1 + (1 + t) * ((1 + t) * (1 + m * t)) by c2 G.two, G.two]
  refine Valuation.map_one_add_of_lt _ ?_
  rw [map_mul, map_mul]
  refine mul_lt_one_of_lt_of_le h (mul_le_one' h.le (Valuation.map_add_le _ (map_one _).le ?_))
  rw [map_mul]; exact mul_le_one' (G.const d m hm) h1

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "T" => twentieth_root_of_J K t
theorem solution_structure_valuation_derivation_core.one_2 {C : descent_data_structure_valuation_derivation_core_2 K t} {μ φ a δ n : unit_ball_subring_valuation_derivation_core K t} (N : solution_structure_valuation_derivation_core C μ φ a δ) (hφ : cross_pair_norm φ < 1) (ha : ¬ cross_pair_norm a < 1) (hn : element_in_image_of_embedding n)
    (hσ : cross_pair_norm (μ * a - n * (1 + T)) < 1) (h : n = 0 ∧ cross_pair_norm μ < 1 ∨ cross_pair_norm n = 1 ∧ cross_pair_norm (1 + n) = 1) : cross_pair_norm μ < 1 ∧ ∃ v c g s, element_in_image_of_embedding v ∧
      element_in_image_of_embedding c ∧ element_in_image_of_embedding g ∧ cross_pair_norm v = 1 ∧ a = (v - φ * (c + g)) * T + (v - φ * g) + φ * s ∧ cross_pair_norm (s ^ 2 - v * T) < 1 := by
  have ga := N.ga
  have gp := C.gp
  have h_homogeneous_dynamics := N.h_homogeneous_dynamics
  obtain ⟨v, color_branch_selection, -, ho⟩ := C.single_function_approximation (f := 1 + T) (by gg) (fun R v => by
    rw [map_add, map_one]; exact valuation_structure_valuation_derivation_core.one_plus_t_ne_zero_lemma (R.theta_diff_in_valuation_subring v)) ga
  obtain ⟨e, f, s, ce, cf, log2_color_count, idempotent_commutes_with_a, rfl, hf⟩ : ∃ e f s, element_in_image_of_embedding e ∧ element_in_image_of_embedding f ∧ mem_gauss_valuation_set 1 s ∧ a - v * (1 + T) = e * s ∧ φ = e * f ∧
      (f = 1 ∨ cross_pair_norm f < 1 ∧ ¬ cross_pair_norm s < 1) := by
    rcases le_or_gt (cross_pair_norm (a - v * (1 + T))) (cross_pair_norm φ) with b | b
    · obtain ⟨s, e_image_finset, -, log2_color_count⟩ := N.homogeneous_dynamical_system.factor_unit_valuation_le b
      exact ⟨φ, 1, s, N.homogeneous_dynamical_system, element_in_image_of_embedding.one_2, log2_color_count 1 (by gg), e_image_finset, (mul_one _).symm, Or.inl rfl⟩
    · obtain ⟨e, ce, he⟩ := exists_unit_with_same_valuation (a - v * (1 + T))
      obtain ⟨s, e_image_finset, -, log2_color_count⟩ := ce.factor_unit_valuation_le he.ge
      obtain ⟨f, eval_shifted, cf, -⟩ := ce.factor_unit_valuation_le (b.le.trans he.ge)
      exact ⟨e, f, s, ce, cf N.homogeneous_dynamical_system, log2_color_count 1 (by gg), e_image_finset, eval_shifted, Or.inr ⟨ce.valuation_lt_of_unit_mul (((congrArg cross_pair_norm eval_shifted.symm).trans_lt b).trans_eq he.symm),
        fun z => (ce.lower_tail_sup (ne_zero_of_norm_pos (((norm_nonneg_valuation_derivation_core _).trans_lt b).trans_eq he.symm)) z).ne ((congrArg cross_pair_norm e_image_finset.symm).trans he.symm)⟩⟩
  have e0 : e ≠ 0 := left_ne_zero_of_mul N.phi_is_nonzero
  have char_coeff_map_range : ∀ (k : ℕ) (x w : unit_ball_subring_valuation_derivation_core K t), x = e ^ k * (e * f * w) → cross_pair_norm x < cross_pair_norm (e ^ k) := fun k x w hx =>
    (congrArg cross_pair_norm hx).trans_lt ((ce.pow k).lower_tail_sup (pow_ne_zero k e0) ((valuation_mul_le_left _ _).trans_lt hφ))
  obtain ⟨c, cc, rfl⟩ := color_branch_selection.H_sq_root two_pos
  obtain rfl : a = c ^ 2 * (1 + T) + e * s := by linear_combination idempotent_commutes_with_a
  obtain ⟨w, hw⟩ := diophantine_eighth_power_identity μ e f (c ^ 2) s T N.two
  obtain ⟨u, u', unit_determinant_in_group, h_int_div_coe_div, e2⟩ := N.valuation_power_monotone (s := (s ^ 8 + f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4) * T ^ 4) * C.p)
    (y := (c ^ 2) ^ 8 * T * C.p) (y' := ((c ^ 2) ^ 8 + (e * f) ^ 8 * (c ^ 2) ^ 4) * C.p) (ce.pow 8)
    (char_coeff_map_range 8 _ (f ^ 8 * (e * f) ^ 7 * μ ^ 2) (by ring)) (by gg) (by gg) (char_coeff_map_range 8 _ (w * C.p) (by rw [hw]; ring))
  obtain ⟨R, ⟨o, main_composite_vanishing_transfer, hs, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.existence_of_solution_decomposition [(1, s), (3, u), (3, u')]
    (s := (s * (1 + T) + f * δ * (T + μ * (c ^ 2 * (1 + T) + e * s))) ^ 4 * C.p) (y₀ := c ^ 8 * T * C.p)
    (y₁ := c ^ 8 * C.p) ⟨log2_color_count, unit_determinant_in_group, h_int_div_coe_div⟩ (ce.pow 4) (char_coeff_map_range 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 2) (by ring)) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := ramsey_all_set_countable (K := K) (t := t) (norm_pos_of_ne_zero_valuation_derivation_core (pow_ne_zero 4 e0))
      have two := (hψ 2).2 (char_coeff_map_range 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 4) (by linear_combination N.two))
      rw [← hψ]
      generalize T + μ * (c ^ 2 * (1 + T) + e * s) = x
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at two ⊢
      c2 two, two)
  obtain ⟨r, hr⟩ := N.product_upper_set
  have drop_first_var_aeval : element_in_image_of_embedding (f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4)) := by cn
  have eval_shifted := fun v => (map_mul _ _ _).symm.trans (R.z hφ v)
  have e_image_finset : ∀ v, R.ρ v μ * (R.ρ v c ^ 2 * (1 + R.T v) + R.ρ v e * R.ρ v s) = R.ρ v n * (1 + R.T v) := fun v => by
    have := R.z hσ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    exact sub_eq_zero.1 this
  have pair_sup : ∀ v, R.ρ v C.p = (R.T v + R.ρ v n * (1 + R.T v)) * (1 + R.ρ v n * (1 + R.T v)) := fun v => by
    have := R.z C.speed v
    rw [N.hx, N.hz] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [eval_shifted v, zero_mul, add_zero, e_image_finset v] at this
    exact sub_eq_zero.1 this
  choose k hk k' hk' bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2 h_weight_3 using fun v => valuation_structure_valuation_derivation_core.one_2 (d := R.ρ v δ) (R.theta_diff_in_valuation_subring v) (data_struct.case_analysis_map cf v) (data_struct.case_analysis_map cc v) (data_struct.case_analysis_map hn v)
    (data_struct.case_analysis_map drop_first_var_aeval v) (hs.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (eval_shifted v) (by
      have := congrArg (R.ρ v) hr
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rw [eval_shifted v, zero_pow (by norm_num), zero_mul, zero_mul, zero_mul, zero_mul, add_zero] at this
      exact sub_eq_zero.1 (pow_eq_zero_iff four_ne_zero |>.1 this)) (by
      have := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rwa [e_image_finset v, pair_sup v] at this) (by
      have := e2 R v
      rw [map_mul, map_add, map_mul, map_pow, map_pow, pair_sup v] at this
      exact this)
  have key : ∀ j, element_in_image_of_embedding j → (∀ v, k v = R.ρ v j) → ∃ g, element_in_image_of_embedding g ∧ ∀ v, k' v = R.ρ v g ^ 4 := fun j multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 hj => by
    have hs' : R.valuation_structure_valuation_core_properties 1 fun v => R.ρ v s := hs
    have h_good_func_transfer : R.valuation_structure_valuation_core_properties 1 fun v => R.T v := main_composite_vanishing_transfer
    have o' : R.valuation_structure_valuation_core_properties 0 fun _ => 1 := (data_struct.valuation_structure_valuation_core_properties.count_ones element_in_image_of_embedding.one_2).congr fun v => (map_one _).symm
    have hy1 : R.valuation_structure_valuation_core_properties 3 fun v => y v := hy
    obtain ⟨g, cg, hg⟩ := data_struct.existence_from_shifted_elements (j := 3) (k := 4)
      (y := fun v => R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) o main_composite_vanishing_transfer hk' 0 0 (by kernel_induced_distance o)
      (fun v d b => valuation_structure_valuation_derivation_core.valuation_of_shifted_quadratic (add_mem (data_struct.case_analysis_map hn v) (pow_mem (data_struct.case_analysis_map hn v) 2)) d b)
      (data_struct.valuation_structure_valuation_core_properties.congr (y := fun v => y v + R.ρ v j * (1 + (R.ρ v n + R.ρ v n ^ 2) ^ 2 * R.T v ^ 2)) (by kernel_induced_distance o)
        fun v => by rw [← hj v]; c2 (R.G v).two, bounded_height_and_index_main_implication v)
      (data_struct.valuation_structure_valuation_core_properties.congr (y := fun v => (R.ρ v s + R.ρ v f * R.ρ v c * (R.T v + R.ρ v n * (1 + R.T v))) ^ 4 +
        R.ρ v j * R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) (by kernel_induced_distance o)
        fun v => by rw [← hj v]; c2 (R.G v).two, bounded_rational_projection_from_linear_map v)
    obtain ⟨g', cg', rfl⟩ := cg.H_sq_root four_pos
    exact ⟨g', cg', fun v => by rw [hg v, map_pow]⟩
  rcases hf with rfl | ⟨hf, hs1⟩
  · simp only [mul_one, map_one, one_mul, one_pow] at *
    have implies_E : cross_pair_norm (c ^ 2) = 1 := le_antisymm (norm_le_one_valuation_derivation_core _) (le_of_not_gt fun b =>
      ha (valuation_add_lt_max ((valuation_mul_le_left _ _).trans_lt b) ((valuation_mul_le_left _ _).trans_lt hφ)))
    rcases h with ⟨rfl, hμ⟩ | ⟨h1, h2⟩
    · have eval2_hom_from_base : ∀ v, k v = R.ρ v (c ^ 4) := fun v => (R.G v).sq_eq_sq_implies_eq_quartic_decomposition_identities (by
        rw [← nonzero_weight_existence_main_implication_chains_2 v]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
        rw [R.z hμ v]; ring)
      obtain ⟨g, cg, hg⟩ := key _ (cc.pow 4) eval2_hom_from_base
      refine ⟨hμ, c ^ 2, c, g, s + c * T + g * (1 + T), color_branch_selection, cc, cg, implies_E, by ring, (R.ker _).2 fun v => ?_⟩
      have := bounded_rational_projection_from_linear_map v
      rw [hg v, eval2_hom_from_base v] at this
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      exact sub_eq_zero.2 ((R.G v).sq_eq_sq_implies_eq_quartic_decomposition_identities (by c2 (R.G v).two, this))
    · exfalso
      have g23_has_valuation_one := R.nz hn h1 R.root
      have product_le_exponential := R.nz (element_in_image_of_embedding.one_2.add hn) h2 R.root
      have card_le_two_pow_threshold := R.nz color_branch_selection implies_E R.root
      have complex_expression_le_bound := e_image_finset R.root
      rw [eval_shifted, zero_mul, add_zero, ← mul_assoc] at complex_expression_le_bound
      have bound_le_two_pow_threshold := mul_right_cancel₀ (valuation_structure_valuation_derivation_core.one_plus_t_ne_zero_lemma (R.theta_diff_in_valuation_subring R.root)) complex_expression_le_bound
      have poly_struct_invariance := h_weight_3 R.root
      rw [← nonzero_weight_existence_main_implication_chains_2] at poly_struct_invariance
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at product_le_exponential card_le_two_pow_threshold poly_struct_invariance
      refine mul_ne_zero (pow_ne_zero 4 card_le_two_pow_threshold) (mul_ne_zero (pow_ne_zero 7 product_le_exponential) (pow_ne_zero 3 g23_has_valuation_one)) ?_
      rw [← mul_pow (R.ρ R.root μ), bound_le_two_pow_threshold] at poly_struct_invariance
      c2 (R.G R.root).two, poly_struct_invariance
  · have eval2_hom_from_base : ∀ v, k v = R.ρ v 0 := fun v => (R.G v).sq_eq_sq_implies_eq_quartic_decomposition_identities (by
      rw [← nonzero_weight_existence_main_implication_chains_2 v]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z hf v]; ring)
    obtain ⟨g, cg, hg⟩ := key _ element_in_image_of_embedding.zero_2 eval2_hom_from_base
    refine (hs1 (ho e s g ce e0 idempotent_commutes_with_a cg ((R.ker _).2 fun v => ?_))).elim
    have := bounded_rational_projection_from_linear_map v
    rw [hg v, eval2_hom_from_base v, R.z hf v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 ((R.G v).sq_eq_sq_implies_eq_quartic_decomposition_identities ((R.G v).sq_eq_sq_implies_eq_quartic_decomposition_identities (by linear_combination this)))

end bounded_height_framework.valuation_derivation_core
