import Proofs.char_two_valuation_identities

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open bounded_height_framework.derivation_valuation_complex

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "T" => twentieth_root_of_J K t

structure poly_degree_bound_structure (C : descent_data_structure_valuation_derivation_core_2 K t) (μ π a δ s w b c r n Q : unit_ball_subring_valuation_derivation_core K t) : Prop extends solution_structure_valuation_derivation_core C μ (π ^ 2) a δ where
  hμ : cross_pair_norm μ < 1
  hπ : cross_pair_norm π < 1
  dynamical_system : element_in_image_of_embedding π
  option_indexed_sequence : element_in_image_of_embedding w
  tuple_x : element_in_image_of_embedding b
  cc : element_in_image_of_embedding c
  log2_color_count : mem_gauss_valuation_set 1 s
  full_step_window_sub : mem_gauss_valuation_set 1 r
  ha : a = 1 + T + π ^ 2 * (s + w)
  hs : cross_pair_norm (s ^ 2 - T) < 1
  hd : δ = b * T + c + π * r
  hb : b ^ 2 = 1 + π ^ 2 * b
  hc : c ^ 2 = 1 + π ^ 2 * w
  hQ : Q = s * (1 + T) + π * r * T + (w + c) * T
  hr : r ^ 2 = Q + n
  hn : cross_pair_norm (n ^ 2) ≤ max (cross_pair_norm (μ ^ 2)) (cross_pair_norm ((π ^ 2) ^ 2 * μ))

variable {C : descent_data_structure_valuation_derivation_core_2 K t} {μ π a δ s w b c r n Q : unit_ball_subring_valuation_derivation_core K t}
theorem solution_structure_valuation_derivation_core.submodule_map_by_matrix (N : solution_structure_valuation_derivation_core C μ (π ^ 2) a δ) (hμ : cross_pair_norm μ < 1) (hπ : cross_pair_norm π < 1) (dynamical_system : element_in_image_of_embedding π) (option_indexed_sequence : element_in_image_of_embedding w) (log2_color_count : mem_gauss_valuation_set 1 s)
    (ha : a = 1 + T + π ^ 2 * (s + w)) (hs : cross_pair_norm (s ^ 2 - T) < 1) : ∃ b c r n Q, poly_degree_bound_structure C μ π a δ s w b c r n Q := by
  have exists_renaming_subgroup_2 := N.exists_renaming_subgroup_2
  obtain ⟨b, tuple_x, hb⟩ := C.exists_solution_quadratic_eq N.homogeneous_dynamical_system
  obtain ⟨c, cc, hc⟩ := (show element_in_image_of_embedding (1 + π ^ 2 * w) by cn).H_sq_root two_pos
  obtain ⟨sum_three_permuted_u_equals_one, h0⟩ := N.product_upper_set
  obtain ⟨m, hm, -⟩ := N.homogeneous_dynamical_system.factor_unit_valuation_le (norm_le_of_pow_norm_le four_ne_zero ((congrArg cross_pair_norm (h0.trans
    (show _ = (π ^ 2) ^ 4 * ((π ^ 2) ^ 4 * μ ^ 2 * sum_three_permuted_u_equals_one) by ring))).trans_le (valuation_mul_le_left _ _)))
  have h1 : (m ^ 2) ^ 2 = ((π ^ 2) ^ 2 * μ) ^ 2 * sum_three_permuted_u_equals_one :=
    mul_left_cancel₀ (pow_ne_zero 4 N.phi_is_nonzero) (by rw [hm] at h0; linear_combination h0)
  obtain ⟨z, hz⟩ : ∃ z, (δ - b * T - c) ^ 2 = π ^ 2 * (s * (1 + T) + (δ - b * T - c) * T + (w + c) * T + (μ * z + m)) :=
    ⟨δ * a + μ ^ 3 * (π ^ 2) ^ 7 * (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)), by
      linear_combination hm + (1 + T) * ha - hc - T ^ 2 * hb +
        (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)) * N.two⟩
  obtain ⟨r, hr, -, full_step_window_sub⟩ := dynamical_system.factor_unit_valuation_le (norm_le_of_pow_norm_le two_ne_zero ((congrArg cross_pair_norm hz).trans_le (valuation_mul_le_left _ _)))
  refine ⟨b, c, r, μ * z + m, _, N, hμ, hπ, dynamical_system, option_indexed_sequence, tuple_x, cc, log2_color_count, full_step_window_sub 1 (by gg), ha, hs, by linear_combination hr, hb, hc,
    rfl, mul_left_cancel₀ N.phi_is_nonzero (by rw [hr] at hz; linear_combination hz), ?_⟩
  have h2 := norm_le_of_pow_norm_le two_ne_zero ((congrArg cross_pair_norm h1).trans_le (valuation_mul_le_left _ _))
  rcases le_total (cross_pair_norm m) (cross_pair_norm μ) with h | h
  · refine le_max_of_le_left ?_
    rw [norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core]; exact pow_le_pow_left₀ (norm_nonneg_valuation_derivation_core _) (valuation_add_le_max_valuation_derivation_core_2 (valuation_mul_le_left _ _) h) 2
  · refine le_max_of_le_right (le_trans ?_ h2)
    rw [norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core]; exact pow_le_pow_left₀ (norm_nonneg_valuation_derivation_core _) (valuation_add_le_max_valuation_derivation_core_2 ((valuation_mul_le_left _ _).trans h) le_rfl) 2

namespace poly_degree_bound_structure
variable (N : poly_degree_bound_structure C μ π a δ s w b c r n Q)
include N
omit [IsAlgClosed K]
theorem q_is_unit : mem_gauss_valuation_set 2 Q := by
  have := N.log2_color_count; have := N.full_step_window_sub; have := N.dynamical_system; have := N.option_indexed_sequence; have := N.cc
  rw [N.hQ]; gg
theorem exists_lift_with_decomposition (L : List (ℕ × unit_ball_subring_valuation_derivation_core K t)) {l S y₀ y₁ : unit_ball_subring_valuation_derivation_core K t} (hL : L.Forall fun q => mem_gauss_valuation_set q.1 q.2) (cl : element_in_image_of_embedding l)
    (h1 : cross_pair_norm (μ ^ 2) < cross_pair_norm l) (g₀ : mem_gauss_valuation_set 3 y₀) (g₁ : mem_gauss_valuation_set 3 y₁) (h : cross_pair_norm (Q ^ 4 * C.p - l * S - T ^ 7 * y₀ - y₁) < cross_pair_norm l) :
    ∃ R : data_struct K t, R.compatibility_condition_extension_data_boundedness L ∧ ∃ y y', R.valuation_structure_valuation_core_properties 3 y ∧ R.valuation_structure_valuation_core_properties 3 y' ∧ ∀ v, R.ρ v S = R.T v ^ 7 * y v + y' v := by
  have := N.dynamical_system; have := N.tuple_x; have := N.cc; have := C.gp
  have u := fun {f g : unit_ball_subring_valuation_derivation_core K t} => (N.homogeneous_dynamical_system.pow 4).up (f := f) (g := g) (pow_ne_zero 4 N.tosolution_structure_valuation_derivation_core.phi_is_nonzero)
  refine N.tosolution_structure_valuation_derivation_core.existence_of_solution_decomposition L (π := (π ^ 2) ^ 4 * l) (y₀ := (π ^ 2) ^ 4 * y₀ + b ^ 8 * T * C.p)
    (y₁ := (π ^ 2) ^ 4 * y₁ + c ^ 8 * C.p) hL (by cn)
    ((congrArg cross_pair_norm (by ring)).trans_lt (u ((valuation_mul_le_right_valuation_derivation_core ((π ^ 2) ^ 4) _).trans_lt h1))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := ramsey_all_set_countable (K := K) (t := t) ((norm_nonneg_valuation_derivation_core _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u h1)
  have unit_valuation_of_u3 := congrArg ψ N.two
  rw [← hψ, show a * (1 + T) + π ^ 2 * δ * (T + μ * a) = c ^ 2 + b ^ 2 * T ^ 2 + 2 * T + π ^ 2 * (Q + μ * (δ * a)) by
    linear_combination (1 + T) * N.ha + π ^ 2 * T * N.hd - N.hc - T ^ 2 * N.hb - π ^ 2 * N.hQ]
  generalize δ * a = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 unit_valuation_of_u3 ⊢
  have two : (2 : B) = 0 := by linear_combination unit_valuation_of_u3 + ψ μ ^ 2 * ψ π ^ 8 * g2
  c2 two, g1 + ψ μ ^ 2 * ψ x ^ 4 * ψ C.p * g2
theorem exists_pair_decomposition {l S y y' : unit_ball_subring_valuation_derivation_core K t} (cl : element_in_image_of_embedding l) (h1 : cross_pair_norm (μ ^ 2) < cross_pair_norm l) (h2 : cross_pair_norm ((π ^ 2) ^ 2 * μ) < cross_pair_norm l) (hy : mem_gauss_valuation_set 3 y)
    (hy' : mem_gauss_valuation_set 3 y') (h : cross_pair_norm ((s ^ 2 + T + π ^ 2 * s) ^ 4 * C.p - l ^ 2 * S - T ^ 7 * y - y') < cross_pair_norm (l ^ 2)) :
    ∃ u u', mem_gauss_valuation_set 3 u ∧ mem_gauss_valuation_set 3 u' ∧ ∀ (R : data_struct K t) v, R.ρ v S = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.dynamical_system; have := N.option_indexed_sequence; have := C.gp
  have u := fun {f g : unit_ball_subring_valuation_derivation_core K t} => (N.homogeneous_dynamical_system.pow 8).up (f := f) (g := g) (pow_ne_zero 8 N.tosolution_structure_valuation_derivation_core.phi_is_nonzero)
  refine N.tosolution_structure_valuation_derivation_core.valuation_power_monotone (π := (π ^ 2) ^ 8 * l ^ 2) (y := (π ^ 2) ^ 8 * y + T * C.p)
    (y' := (π ^ 2) ^ 8 * y' + ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * (1 + π ^ 2 * w) ^ 4) * C.p) (by cn)
    ((congrArg cross_pair_norm (by ring)).trans_lt (u ((valuation_mul_le_right_valuation_derivation_core ((π ^ 2) ^ 4) _).trans_lt (norm_mul_lt_sq_of_lt_le h2 h2.le)))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := ramsey_all_set_countable (K := K) (t := t) ((norm_nonneg_valuation_derivation_core _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u (norm_mul_lt_sq_of_lt_le h1 h1.le))
  have unit_valuation_of_u3 := congrArg ψ N.two
  rw [← hψ, show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
  generalize 1 + π ^ 2 * w = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 unit_valuation_of_u3 ⊢
  have two : (2 : B) = 0 := by linear_combination unit_valuation_of_u3 + g2
  c2 two, g1
theorem rho_x_equals_T (R : data_struct K t) (v : R.V) : R.ρ v C.x = R.T v := by
  rw [N.hx, map_add, map_mul, R.z N.hμ, zero_mul, add_zero]
theorem rho_z_equals_one (R : data_struct K t) (v : R.V) : R.ρ v C.z = 1 := by
  rw [N.hz, map_add, map_mul, R.z N.hμ, zero_mul, add_zero, map_one]
theorem rho_p_equals_T (R : data_struct K t) (v : R.V) : R.ρ v C.p = R.T v := by
  have := R.z C.speed v
  rwa [map_sub, map_mul, N.rho_x_equals_T, N.rho_z_equals_one, mul_one, sub_eq_zero] at this
theorem int_to_zmod_reduction (R : data_struct K t) (v : R.V) : R.ρ v s ^ 2 = R.T v := by
  have := R.z N.hs v
  rwa [map_sub, map_pow, sub_eq_zero] at this
theorem small : cross_pair_norm (w + c) < 1 := by
  have z : mem_gauss_valuation_set 3 (0 : unit_ball_subring_valuation_derivation_core K t) := (mem_gauss_valuation_set.count_ones element_in_image_of_embedding.zero_2).mono (by decide)
  obtain ⟨R, -, y, y', hy, hy', e⟩ := N.exists_lift_with_decomposition [] (S := Q ^ 4 * C.p) trivial element_in_image_of_embedding.one_2
    (by rw [norm_of_one, pow_two]; exact (valuation_mul_le_left _ _).trans_lt N.hμ) z z (by simp [norm_of_zero_valuation_derivation_core, norm_of_one])
  refine (R.ker _).2 fun v => ?_
  have e1 := e v
  have h0 := data_struct.case_analysis_map (R := R) (N.option_indexed_sequence.add N.cc) v
  have h1 := hy.1 v
  have h2 := hy'.1 v
  rw [N.hQ] at e1
  generalize w + c = h at *
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e1
  rw [R.z N.hπ, N.rho_p_equals_T] at e1
  have := valuation_structure_valuation_derivation_core.height_2_forces_zero (x := R.ρ v h ^ 4 * R.T v) (y := y v + 1) (y' := y' v + R.T v ^ 3) (R.theta_diff_in_valuation_subring v) (by hh) (by hh) (by hh)
    (by c2 (R.G v).two, e1 + (R.ρ v s ^ 2 + R.T v) * (1 + R.T v) ^ 4 * R.T v * N.int_to_zmod_reduction R v)
  exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (valuation_structure_valuation_derivation_core.t_ne_zero_lemma (R.theta_diff_in_valuation_subring v)))
theorem rho_Q_squared_formula (R : data_struct K t) (v : R.V) : R.ρ v Q ^ 2 = R.T v * (1 + R.T v) ^ 2 := by
  rw [N.hQ, map_add, map_add, map_mul, map_mul, map_mul, map_mul, R.z N.hπ, R.z N.small, map_add, map_one]
  linear_combination (1 + R.T v) ^ 2 * N.int_to_zmod_reduction R v
theorem both {k k' j m : unit_ball_subring_valuation_derivation_core K t} (pair_eliminate : element_in_image_of_embedding k) (h_computable_k : element_in_image_of_embedding k') (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : element_in_image_of_embedding j)
    (h : cross_pair_norm ((C.z ^ 8 - 1) * C.p - j * (k * T ^ 8 + k') * (C.x * C.z)) ≤ cross_pair_norm m) :
    cross_pair_norm (T * C.x' - C.x * C.t' - -(j * k) * C.x * T) ≤ cross_pair_norm m ∧ cross_pair_norm (C.z' - j * k' * C.z) ≤ cross_pair_norm m := by
  have := C.nested_aeval_evaluation_map; have := C.degree_shifted_map; have := C.h_renaming_exists_2; have := C.h_renaming_exists_3
  have h1 := (C.valuation_bound_sum_T7 (y := -(C.z * (T * C.x' - C.x * C.t' - -(j * k) * C.x * T))) (y' := C.x * (C.z' - j * k' * C.z))
    (by gg) (by gg)).trans ((congrArg cross_pair_norm (by rw [C.diff_eighth_powers]; ring)).trans_le h)
  rwa [norm_neg_eq_norm_valuation_derivation_core, C.unit_mul_preserves_order fun R v => by rw [N.rho_z_equals_one]; exact one_ne_zero,
    C.unit_mul_preserves_order fun R v => by rw [N.rho_x_equals_T]; exact valuation_structure_valuation_derivation_core.t_ne_zero_lemma (R.theta_diff_in_valuation_subring v), max_le_iff] at h1
end poly_degree_bound_structure

end bounded_height_framework.valuation_derivation_core
