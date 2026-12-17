import Proofs.z4_polynomial_identity
import Proofs.diophantine_height_system
import Proofs.char_two_valuation_identities

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open bounded_height_framework.derivation_valuation_complex

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "T" => twentieth_root_of_J K t

structure descent_data_structure_valuation_derivation_core_3 (C : descent_data_structure_valuation_derivation_core_2 K t) (al p q k l r s j : unit_ball_subring_valuation_derivation_core K t) : Prop where
  mv_poly_add_coeff : element_in_image_of_embedding al
  cp : element_in_image_of_embedding p
  int_to_rat_coe : element_in_image_of_embedding q
  pair_eliminate : element_in_image_of_embedding k
  cl : element_in_image_of_embedding l
  multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : element_in_image_of_embedding j
  h2 : al ^ 4 = 2
  one : ∀ (R : data_struct K t) v, R.ρ v p = 1 ∧ R.ρ v q = 1 ∧ R.ρ v k = 1 ∧ R.ρ v l = 1 ∧ R.ρ v j = 1 ∧ R.ρ v C.x = R.T v ∧
    R.ρ v C.z = 1 ∧ R.ρ v al = 0
  full_step_window_sub : mem_gauss_valuation_set 2 r
  log2_color_count : mem_gauss_valuation_set 2 s
  ha : C.x ^ 2 + k * T ^ 2 - al * p * C.z = al ^ 2 * r
  hc : C.z ^ 2 + l - al * q * (C.x * T) = al ^ 2 * s
  n1 : ∃ y y', mem_gauss_valuation_set 3 y ∧ mem_gauss_valuation_set 3 y' ∧ cross_pair_norm (j * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ cross_pair_norm (al ^ 13)
  norm_of_two_eq_half : ∃ y y', mem_gauss_valuation_set 3 y ∧ mem_gauss_valuation_set 3 y' ∧ cross_pair_norm (j * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ cross_pair_norm (al ^ 13)
  hw : ∀ (L : List (ℕ × unit_ball_subring_valuation_derivation_core K t)) (π S y₀ y₁ : unit_ball_subring_valuation_derivation_core K t), (L.Forall fun q => mem_gauss_valuation_set q.1 q.2) → element_in_image_of_embedding π → cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K t) ≤ cross_pair_norm π →
    mem_gauss_valuation_set 3 y₀ → mem_gauss_valuation_set 3 y₁ → T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5 = π * S + (T ^ 7 * y₀ + y₁) → ∃ R : data_struct K t, R.compatibility_condition_extension_data_boundedness L ∧
      ∃ y y', R.valuation_structure_valuation_core_properties 3 y ∧ R.valuation_structure_valuation_core_properties 3 y' ∧ ∀ v, R.ρ v (j * S) = R.T v ^ 7 * y v + y' v
  alg_closed_sqrt : ∃ S, cross_pair_norm (S ^ 2 - T) < 1
  one_le_I1 : ∀ π g d d', element_in_image_of_embedding π → π ≠ 0 → r = π * g → element_in_image_of_embedding d → element_in_image_of_embedding d' → cross_pair_norm (g - (d * T ^ 2 + d' * C.z)) < 1 → cross_pair_norm g < 1
  three_le_two_pow_I1 : ∀ π g d d', element_in_image_of_embedding π → π ≠ 0 → s = π * g → element_in_image_of_embedding d → element_in_image_of_embedding d' → cross_pair_norm (g - (d * 1 + d' * (C.x * T))) < 1 → cross_pair_norm g < 1

namespace descent_data_structure_valuation_derivation_core_3
variable {C : descent_data_structure_valuation_derivation_core_2 K t} {al p q k l r s j : unit_ball_subring_valuation_derivation_core K t} (N : descent_data_structure_valuation_derivation_core_3 C al p q k l r s j)
include N
theorem index_two : al ≠ 0 := by rintro rfl; exact C.two_nonzero (by simpa using N.h2.symm)
theorem g13_has_valuation_one : cross_pair_norm al < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  exact (R.ker _).2 fun v => (N.one R v).2.2.2.2.2.2.2
theorem polynomial_decomposition_via_divisibility {y m f g : unit_ball_subring_valuation_derivation_core K t} (cayley_transform_cayley_transform_exponential : element_in_image_of_embedding y) (hy : cross_pair_norm (al ^ 7) < cross_pair_norm y) (hM : p ^ 2 * q ^ 2 - k * l = y * m)
    (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) :
    (∃ u u', mem_gauss_valuation_set 3 u ∧ mem_gauss_valuation_set 3 u' ∧ ∀ (R : data_struct K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s ^ 3 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u') ∧
    ∃ u u', mem_gauss_valuation_set 3 u ∧ mem_gauss_valuation_set 3 u' ∧ ∀ (R : data_struct K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.ρ v r ^ 3 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.mv_poly_add_coeff; have := N.cp; have := N.int_to_rat_coe; have := N.pair_eliminate; have := N.cl; have := N.multilinear_expansion_multilinear_expansion_and_weighted_bounds_2; have := C.nested_aeval_evaluation_map; have := C.degree_shifted_map
  have lt : cross_pair_norm (al ^ 13) < cross_pair_norm (al ^ 6 * y) :=
    (congrArg cross_pair_norm (by ring)).trans_lt ((N.mv_poly_add_coeff.pow 6).up (pow_ne_zero 6 N.index_two) hy)
  have key : ∀ {X S V y₀ y₁ : unit_ball_subring_valuation_derivation_core K t}, X = al ^ 6 * y * S + al ^ 13 * V + (T ^ 7 * y₀ + y₁) → mem_gauss_valuation_set 3 y₀ → mem_gauss_valuation_set 3 y₁ →
      (∃ z z', mem_gauss_valuation_set 3 z ∧ mem_gauss_valuation_set 3 z' ∧ cross_pair_norm (j * X - (T ^ 7 * z + z')) ≤ cross_pair_norm (al ^ 13)) →
      ∃ u u', mem_gauss_valuation_set 3 u ∧ mem_gauss_valuation_set 3 u' ∧ ∀ (R : data_struct K t) v, R.ρ v (j * S) = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
    rintro X S V y₀ y₁ rfl permuted_u_nonzero g1 ⟨z, z', degree_shifted_map, h_renaming_exists_2, h⟩
    exact C.prod_X_over_list (π := al ^ 6 * y) (y := z - j * y₀) (y' := z' - j * y₁) (by cn) (by gg) (by gg)
      (((congrArg cross_pair_norm (by ring)).trans_le (valuation_sub_le_max_valuation_derivation_core h (valuation_mul_le_left _ (j * V)))).trans_lt lt)
  obtain ⟨W, V, e⟩ := diophantine_representation_ac9 N.h2 N.ha N.hc hM hr hs
  obtain ⟨W', V', e'⟩ := diophantine_representation_a9c N.h2 N.ha N.hc hM hr hs
  obtain ⟨u, u', unit_determinant_in_group, h_int_div_coe_div, h⟩ := key e (by gg) (by gg) (by simpa only [mul_assoc] using N.n1)
  obtain ⟨w, w', prod_X_over_list, h_prod_over_list, h'⟩ := key e' (by gg) (by gg) (by simpa only [mul_assoc] using N.norm_of_two_eq_half)
  refine ⟨⟨u, u', unit_determinant_in_group, h_int_div_coe_div, fun R v => ?_⟩, w, w', prod_X_over_list, h_prod_over_list, fun R v => ?_⟩
  · obtain ⟨g23_has_valuation_one, product_le_exponential, -, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold⟩ := N.one R v
    have := h R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [g23_has_valuation_one, product_le_exponential, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold] at this
    c2 (R.G v).two, this
  · obtain ⟨g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold, -, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold⟩ := N.one R v
    have := h' R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold] at this
    c2 (R.G v).two, this
theorem one_point_to_flag (L : List (ℕ × unit_ball_subring_valuation_derivation_core K t)) {y m f : unit_ball_subring_valuation_derivation_core K t} (hL : L.Forall fun q => mem_gauss_valuation_set q.1 q.2) (cayley_transform_cayley_transform_exponential : element_in_image_of_embedding y)
    (hM : k * q ^ 2 - l * p ^ 2 = y * m) (hr : al ^ 2 = y * f) : ∃ R : data_struct K t, R.compatibility_condition_extension_data_boundedness L ∧
      ∃ z z', R.valuation_structure_valuation_core_properties 3 z ∧ R.valuation_structure_valuation_core_properties 3 z' ∧ ∀ v, R.T v * (R.ρ v m * R.T v ^ 4 + R.ρ v f * (R.T v ^ 4 * R.ρ v s +
        R.T v ^ 2 * R.ρ v r + R.T v ^ 4 * R.ρ v r ^ 2 + R.ρ v s ^ 2)) = R.T v ^ 7 * z v + z' v := by
  have := N.mv_poly_add_coeff; have := N.cp; have := N.int_to_rat_coe; have := N.pair_eliminate; have := N.cl; have := C.nested_aeval_evaluation_map; have := C.degree_shifted_map
  obtain ⟨W, e⟩ := diophantine_representation_t4_ac5 N.h2 N.ha N.hc hM hr
  obtain ⟨R, hR, z, z', degree_shifted_map, h_renaming_exists_2, h⟩ := N.hw L _ _ _ _ hL (by cn)
    ((congrArg cross_pair_norm (by linear_combination al ^ 2 * hr - N.h2)).trans_le (valuation_mul_le_left (al ^ 2 * y) f)) (by gg) (by gg) e
  refine ⟨R, hR, z, z', degree_shifted_map, h_renaming_exists_2, fun v => ?_⟩
  obtain ⟨g23_has_valuation_one, product_le_exponential, -, -, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold⟩ := N.one R v
  have := h v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  rw [g23_has_valuation_one, product_le_exponential, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold] at this
  c2 (R.G v).two, this
theorem two_element_finset {R : data_struct K t} (o : R.valuation_structure_valuation_core_properties 1 fun _ => 1) (main_composite_vanishing_transfer : R.valuation_structure_valuation_core_properties 1 R.T) {π f g a b d : unit_ball_subring_valuation_derivation_core K t} {i : ∀ v, R.κ v}
    (dynamical_system : element_in_image_of_embedding π) (h0 : π ≠ 0) (hr : r = π * f) (hs : s = π * g) (mv_poly_add_coeff : element_in_image_of_embedding a) (tuple_x : element_in_image_of_embedding b) (cd : element_in_image_of_embedding d)
    (hi : ∀ v, i v ∈ (R.G v).C) (hf : R.valuation_structure_valuation_core_properties 2 fun v => R.ρ v f) (hg : R.valuation_structure_valuation_core_properties 2 fun v => R.ρ v g)
    (e1 : ∀ v, R.ρ v f = i v * R.T v ^ 2 + R.ρ v b) (e2 : ∀ v, R.ρ v g = R.ρ v a * R.T v ^ 2 + (i v + R.ρ v d)) :
    cross_pair_norm f < 1 ∧ cross_pair_norm g < 1 := by
  have h_good_func_transfer : R.valuation_structure_valuation_core_properties 1 fun v => R.T v := main_composite_vanishing_transfer
  obtain ⟨c, cc, hc⟩ := data_struct.existence_from_powered_elements (j := 2) (k := 2) o main_composite_vanishing_transfer hi 0 0
    (data_struct.valuation_structure_valuation_core_properties.congr (y := fun v => R.ρ v g + R.ρ v a * R.T v ^ 2 + R.ρ v d) (by kernel_induced_distance o) fun v => by c2 (R.G v).two, e2 v)
    (data_struct.valuation_structure_valuation_core_properties.congr (y := fun v => R.ρ v f + R.ρ v b) (by kernel_induced_distance o) fun v => by c2 (R.G v).two, e1 v)
  refine ⟨N.one_le_I1 π f c b dynamical_system h0 hr cc tuple_x ((R.ker _).2 fun v => ?_),
    N.three_le_two_pow_I1 π g (c + d) a dynamical_system h0 hs (cc.add cd) mv_poly_add_coeff ((R.ker _).2 fun v => ?_)⟩
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.2.1, ← hc v]; linear_combination e1 v
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.1, ← hc v]; linear_combination e2 v
theorem al_seventh_valuation_lt_al_second : cross_pair_norm (al ^ 7) < cross_pair_norm (al ^ 2) := (congrArg cross_pair_norm (by ring)).trans_lt
  ((N.mv_poly_add_coeff.pow 2).lower_tail_sup (pow_ne_zero 2 N.index_two) ((valuation_mul_le_left al (al ^ 4)).trans_lt N.g13_has_valuation_one))
theorem existence_of_m_dividing_p2q2_minus_kl : ∃ m, element_in_image_of_embedding m ∧ p ^ 2 * q ^ 2 - k * l = al ^ 2 * m := by
  have := N.cp; have := N.int_to_rat_coe; have := N.pair_eliminate; have := N.cl
  have integer_matrix_to_complex : element_in_image_of_embedding (p ^ 2 * q ^ 2 - k * l) := by cn
  obtain ⟨m, hm, cm, -⟩ := (N.mv_poly_add_coeff.pow 2).factor_unit_valuation_le (g := p ^ 2 * q ^ 2 - k * l) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := integer_matrix_to_complex.factor_unit_valuation_le h.le
    have h_norm_bound_8 := integer_matrix_to_complex.valuation_lt_of_unit_mul ((congrArg cross_pair_norm hθ.symm).trans_lt h)
    obtain ⟨⟨u, u', unit_determinant_in_group, h_int_div_coe_div, e⟩, -⟩ := N.polynomial_decomposition_via_divisibility (f := θ * r) (g := θ * s) integer_matrix_to_complex (N.al_seventh_valuation_lt_al_second.trans h) (mul_one _).symm
      (by linear_combination r * hθ) (by linear_combination s * hθ)
    obtain ⟨R, -, -, hu, hu'⟩ := C.red [(3, u), (3, u')] ⟨unit_determinant_in_group, h_int_div_coe_div⟩
    have := e R R.root
    rw [map_mul, map_mul, R.z h_norm_bound_8, map_one] at this
    exact valuation_structure_valuation_derivation_core.no_height5_decomposition (R.theta_diff_in_valuation_subring R.root) (hu.1 _) (hu'.1 _) (by linear_combination this))
  exact ⟨m, cm integer_matrix_to_complex, hm⟩
theorem sup_icIci_family [IsAlgClosed K] : cross_pair_norm r < 1 ∧ cross_pair_norm s < 1 := by
  have := N.cp; have := N.int_to_rat_coe; have := N.pair_eliminate; have := N.cl
  have sigma_embedding_s_component : element_in_image_of_embedding (k * q ^ 2 - l * p ^ 2) := by cn
  obtain ⟨m, cm, hm⟩ := N.existence_of_m_dividing_p2q2_minus_kl
  obtain ⟨d, hd, cd, -⟩ := (N.mv_poly_add_coeff.pow 2).factor_unit_valuation_le (g := k * q ^ 2 - l * p ^ 2) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := sigma_embedding_s_component.factor_unit_valuation_le h.le
    obtain ⟨R, -, z, z', hz, hz', e⟩ := N.one_point_to_flag [] trivial sigma_embedding_s_component (mul_one _).symm hθ
    have := e R.root
    rw [R.z (sigma_embedding_s_component.valuation_lt_of_unit_mul ((congrArg cross_pair_norm hθ.symm).trans_lt h)), map_one] at this
    exact valuation_structure_valuation_derivation_core.no_height5_decomposition (R.theta_diff_in_valuation_subring R.root) (hz.1 _) (hz'.1 _) (by linear_combination this))
  replace cd := cd sigma_embedding_s_component
  obtain ⟨n, h_char_coeff, hn⟩ := (cm.sub_2 cd).H_sq_root four_pos
  obtain rfl : m = n ^ 4 + d := by linear_combination -hn
  obtain ⟨⟨u, u', unit_determinant_in_group, h_int_div_coe_div, e1⟩, w, w', prod_X_over_list, h_prod_over_list, e2⟩ := N.polynomial_decomposition_via_divisibility (N.mv_poly_add_coeff.pow 2) N.al_seventh_valuation_lt_al_second hm rfl rfl
  obtain ⟨R, ⟨o, main_composite_vanishing_transfer, hr, hs, hu, hu', hw, hw'⟩, z, z', hz, hz', ratio_bilinear_derivation_difference⟩ := N.one_point_to_flag
    [(2, r), (2, s), (3, u), (3, u'), (3, w), (3, w')] ⟨N.full_step_window_sub, N.log2_color_count, unit_determinant_in_group, h_int_div_coe_div, prod_X_over_list, h_prod_over_list⟩ (N.mv_poly_add_coeff.pow 2) hd (mul_one _).symm
  obtain ⟨S, hS⟩ := N.alg_closed_sqrt
  replace hr : R.valuation_structure_valuation_core_properties 2 fun v => R.ρ v r := hr
  replace hs : R.valuation_structure_valuation_core_properties 2 fun v => R.ρ v s := hs
  replace hu' : R.valuation_structure_valuation_core_properties 3 fun v => R.ρ v u' := hu'
  replace hw : R.valuation_structure_valuation_core_properties 3 fun v => R.ρ v w := hw
  have h_good_func_transfer : R.valuation_structure_valuation_core_properties 1 fun v => R.T v := main_composite_vanishing_transfer
  choose i hi a ha b hb f1 f2 parametric_hypotheses_imply_cardinality_bound pair_four_eq_and pair_five_eq_ex G_property_6 using fun v => valuation_structure_valuation_derivation_core.height_system_solution (S := R.ρ v S) (f := R.ρ v r) (g := R.ρ v s)
    (u := R.ρ v u) (u' := R.ρ v u') (v := R.ρ v w) (v' := R.ρ v w') (R.theta_diff_in_valuation_subring v)
    (by have := R.z hS v; rwa [map_sub, map_pow, sub_eq_zero] at this) (hr.1 v) (hs.1 v) (data_struct.case_analysis_map h_char_coeff v) (data_struct.case_analysis_map cd v)
    (hu.1 v) (hu'.1 v) (hw.1 v) (hw'.1 v) (hz.1 v) (hz'.1 v)
    (by have := e1 R v; rwa [map_add, map_pow] at this) (by have := e2 R v; rwa [map_add, map_pow] at this)
    (by have := ratio_bilinear_derivation_difference v; rwa [map_one, one_mul] at this)
  obtain ⟨a', mv_poly_add_coeff, idempotent_commutes_with_a⟩ := data_struct.existence_from_powered_elements (j := 6) (k := 9) o main_composite_vanishing_transfer ha 1 2 (data_struct.valuation_structure_valuation_core_properties.congr (by kernel_induced_distance o) parametric_hypotheses_imply_cardinality_bound)
    (data_struct.valuation_structure_valuation_core_properties.congr (by kernel_induced_distance o) pair_four_eq_and)
  obtain ⟨b', tuple_x, matrix_dim⟩ := data_struct.existence_from_powered_elements (j := 9) (k := 6) o main_composite_vanishing_transfer hb 2 1 (data_struct.valuation_structure_valuation_core_properties.congr (by kernel_induced_distance o) pair_five_eq_ex)
    (data_struct.valuation_structure_valuation_core_properties.congr (by kernel_induced_distance o) G_property_6)
  exact N.two_element_finset o main_composite_vanishing_transfer (d := d + a' ^ 2 + b' ^ 2) element_in_image_of_embedding.one_2 one_ne_zero (one_mul _).symm (one_mul _).symm mv_poly_add_coeff tuple_x (by cn) hi hr hs
    (fun v => by rw [← matrix_dim v]; exact f1 v) fun v => by
      rw [map_add, map_add, map_pow, map_pow, ← idempotent_commutes_with_a v, ← matrix_dim v]; linear_combination f2 v
theorem linear_2 [IsAlgClosed K] : cross_pair_norm r ≤ cross_pair_norm (al ^ 5) ∧ cross_pair_norm s ≤ cross_pair_norm (al ^ 5) := by
  obtain ⟨m, cm, hm⟩ := N.existence_of_m_dividing_p2q2_minus_kl
  obtain ⟨r1, s1⟩ := N.sup_icIci_family
  obtain ⟨parameter_y_at_least_one, -, e1⟩ := exists_unit_with_max_valuation r s
  obtain ⟨y, cayley_transform_cayley_transform_exponential, e⟩ := exists_unit_with_max_valuation parameter_y_at_least_one m
  rw [e1] at e
  have g23_has_valuation_one := ((le_max_left _ _).trans (le_max_left _ _)).trans e.ge
  have product_le_exponential := ((le_max_right _ _).trans (le_max_left _ _)).trans e.ge
  suffices h : cross_pair_norm y ≤ cross_pair_norm (al ^ 5) from ⟨g23_has_valuation_one.trans h, product_le_exponential.trans h⟩
  refine le_of_not_gt fun h => ?_
  have residual_vector := ne_zero_of_norm_pos ((norm_nonneg_valuation_derivation_core _).trans_lt h)
  obtain ⟨f, hf, -, product_at_index_definition⟩ := cayley_transform_cayley_transform_exponential.factor_unit_valuation_le g23_has_valuation_one
  obtain ⟨g, hg, -, morphism_b_to_analytic⟩ := cayley_transform_cayley_transform_exponential.factor_unit_valuation_le product_le_exponential
  obtain ⟨n, hn, h_char_coeff, -⟩ := cayley_transform_cayley_transform_exponential.factor_unit_valuation_le ((le_max_right _ _).trans e.ge)
  replace h_char_coeff := h_char_coeff cm
  obtain ⟨⟨u, u', unit_determinant_in_group, h_int_div_coe_div, e2⟩, -⟩ := N.polynomial_decomposition_via_divisibility (m := n) (f := f) (g := g) ((N.mv_poly_add_coeff.pow 2).mul cayley_transform_cayley_transform_exponential)
    ((congrArg cross_pair_norm (by ring)).trans_lt ((N.mv_poly_add_coeff.pow 2).up (pow_ne_zero 2 N.index_two) h)) (by rw [hm, hn, mul_assoc])
    (by linear_combination al ^ 2 * hf) (by linear_combination al ^ 2 * hg)
  obtain ⟨R, o, main_composite_vanishing_transfer, hr, hs, hu, hu'⟩ := C.red [(2, f), (2, g), (3, u), (3, u')] ⟨product_at_index_definition _ N.full_step_window_sub, morphism_b_to_analytic _ N.log2_color_count, unit_determinant_in_group, h_int_div_coe_div⟩
  replace hr : R.valuation_structure_valuation_core_properties 2 fun v => R.ρ v f := hr
  replace hs : R.valuation_structure_valuation_core_properties 2 fun v => R.ρ v g := hs
  replace hu : R.valuation_structure_valuation_core_properties 3 fun v => R.ρ v u := hu
  replace hu' : R.valuation_structure_valuation_core_properties 3 fun v => R.ρ v u' := hu'
  have h_good_func_transfer : R.valuation_structure_valuation_core_properties 1 fun v => R.T v := main_composite_vanishing_transfer
  have ratio_bilinear_derivation_difference : ∀ v, R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) =
      R.T v ^ 7 * R.ρ v u + R.ρ v u' := fun v => by
    have := e2 R v
    rw [R.z r1, R.z s1] at this
    linear_combination this
  choose i hi a ha b hb f1 f2 parametric_hypotheses_imply_cardinality_bound pair_four_eq_and using fun v => valuation_structure_valuation_derivation_core.height_cubic_decomposition (f := R.ρ v f) (g := R.ρ v g) (u := R.ρ v u)
    (u' := R.ρ v u') (R.theta_diff_in_valuation_subring v) (hr.1 v) (hs.1 v) (data_struct.case_analysis_map h_char_coeff v) (hu.1 v) (hu'.1 v) (ratio_bilinear_derivation_difference v)
  obtain ⟨a', mv_poly_add_coeff, idempotent_commutes_with_a⟩ := data_struct.existence_from_powered_elements (j := 3) (k := 7) o main_composite_vanishing_transfer ha 0 0 (hu.congr fun v => by linear_combination -parametric_hypotheses_imply_cardinality_bound v)
    (data_struct.valuation_structure_valuation_core_properties.congr (y := fun v => R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) + R.ρ v u')
      (by kernel_induced_distance o) fun v => by c2 (R.G v).two, ratio_bilinear_derivation_difference v + R.T v ^ 7 * parametric_hypotheses_imply_cardinality_bound v)
  obtain ⟨b', tuple_x, matrix_dim⟩ := data_struct.existence_from_powered_elements (j := 4) (k := 3) o main_composite_vanishing_transfer hb 0 0
    (data_struct.valuation_structure_valuation_core_properties.congr (y := fun v => R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g + R.ρ v a' * R.T v ^ 4)
      (by kernel_induced_distance o) fun v => by c2 (R.G v).two, f1 v + R.T v ^ 2 * f2 v + R.T v ^ 4 * idempotent_commutes_with_a v)
    (hu'.congr fun v => by linear_combination -pair_four_eq_and v)
  obtain ⟨c1, matrix_divisibility_implies_subspace_preservation⟩ := N.two_element_finset o main_composite_vanishing_transfer cayley_transform_cayley_transform_exponential residual_vector hf hg mv_poly_add_coeff tuple_x h_char_coeff hi hr hs (fun v => by rw [← matrix_dim v]; exact f1 v)
    fun v => by rw [← idempotent_commutes_with_a v]; exact f2 v
  have four_element_fin_vector := ratio_bilinear_derivation_difference R.root
  rw [R.z c1, R.z matrix_divisibility_implies_subspace_preservation] at four_element_fin_vector
  have z0 : (R.G R.root).H (R.T R.root) 3 0 := (valuation_structure_valuation_derivation_core.H.case_analysis_map (zero_mem _)).mono (by decide)
  have shifted_cl_index := R.scale_selection_lt_one _ h_char_coeff _ (valuation_structure_valuation_derivation_core.valuation_index_unique (R.theta_diff_in_valuation_subring R.root) (data_struct.case_analysis_map h_char_coeff _) (hu.1 _) (hu'.1 _) z0 z0 (by linear_combination four_element_fin_vector)).1
  exact (max_lt (max_lt ((congrArg cross_pair_norm hf).trans_lt (cayley_transform_cayley_transform_exponential.lower_tail_sup residual_vector c1)) ((congrArg cross_pair_norm hg).trans_lt (cayley_transform_cayley_transform_exponential.lower_tail_sup residual_vector matrix_divisibility_implies_subspace_preservation)))
    ((congrArg cross_pair_norm hn).trans_lt (cayley_transform_cayley_transform_exponential.lower_tail_sup residual_vector shifted_cl_index))).ne e.symm
end descent_data_structure_valuation_derivation_core_3

end bounded_height_framework.valuation_derivation_core
