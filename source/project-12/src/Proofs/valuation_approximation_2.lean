import Proofs.bounded_valuation_elements

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open bounded_height_framework.derivation_valuation_complex

theorem algebraic_identity_mod_p4 {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p k l w b c G i h n Q u a d : B}
    (hs : s ^ 2 + t + p ^ 2 * s - (p ^ 2 * (1 + p ^ 2 * h) * Q + k * t ^ 2 + l * 1) = (p ^ 2) ^ 2 * G)
    (hr : r ^ 2 = Q + (p ^ 2) ^ 2 * n) (hu : (1 + p ^ 2 * h) ^ 2 + u = (p ^ 2) ^ 2 * i)
    (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r) (z_sub_x_ne_zero : (p ^ 2) ^ 8 = 0) :
    (t + (p ^ 2) ^ 2 * u * (a + p ^ 2 * d)) ^ 2 + (1 + ((p ^ 2) ^ 2 * u) ^ 2 * (1 + (p ^ 2) ^ 2 * (k + b ^ 2))) * t ^ 2 -
      ((p ^ 2) ^ 2 * u) ^ 2 * ((1 + p ^ 2 * w) ^ 2 + (p ^ 2) ^ 2 * (l + c ^ 2 + (1 + p ^ 2 * w))) *
        (1 + (p ^ 2) ^ 2 * u * a) = 0 := by
  have modular_difference_expression_derivative : d ^ 2 = b ^ 2 * t ^ 2 + c ^ 2 + p ^ 2 * r ^ 2 := by c2 two, (d + b * t + c + p * r) * hd
  generalize p ^ 2 = f at *
  c2 two, f ^ 4 * u ^ 2 * ((a + 1 + t + f * (s + w) + f ^ 2) * ha + f ^ 2 * modular_difference_expression_derivative + f ^ 2 * hs + f ^ 3 * hr + f ^ 2 * a * hu) +
    u ^ 2 * (G + Q * h + a * c ^ 2 * u + a * f * u * w + a * h ^ 2 + a * i + a * l * u + a * u * w ^ 2 + a * u + f * n) * z_sub_x_ne_zero
theorem real_equality_from_max_bound {e f x : ℝ} (e0 : 0 < e) (e1 : e < 1) (pair_zero_eq_encode_decode_state : 0 < f) (f1 : f < 1)
    (h : x ≤ max ((e ^ 2) ^ 2) (f ^ 2 * e ^ 2)) (h1 : e ^ 3 < e ^ 2 * f → x = e ^ 2 * f)
    (h2 : e ^ 2 * f < e ^ 3 → x = e ^ 3) : e = f := by
  have p : 0 < e ^ 2 := by positivity
  have a : ∀ {u v : ℝ}, u < v → e ^ 2 * u < e ^ 2 * v := fun z => mul_lt_mul_of_pos_left z p
  rcases lt_trichotomy e f with b | b | b
  · rw [h1 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < f by nlinarith)])
      (by linarith [a (show f ^ 2 < f by nlinarith)]))).elim
  · exact b
  · rw [h2 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < e by nlinarith)])
      (by linarith [a (show f ^ 2 < e by nlinarith)]))).elim

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "T" => twentieth_root_of_J K t
theorem poly_degree_bound_structure.fin {C : descent_data_structure_valuation_derivation_core_2 K t} {μ π a δ s w b c r n Q : unit_ball_subring_valuation_derivation_core K t} (N : poly_degree_bound_structure C μ π a δ s w b c r n Q)
    (sp : ∀ k k' m, element_in_image_of_embedding k → element_in_image_of_embedding k' → element_in_image_of_embedding m → m ≠ 0 → cross_pair_norm (T * C.x' - C.x * C.t' - k * C.x * T) ≤ cross_pair_norm (μ * m) →
      cross_pair_norm (C.z' - k' * C.z) ≤ cross_pair_norm (μ * m) → ∃ j, element_in_image_of_embedding j ∧ cross_pair_norm (C.p - j * C.x * C.z) ≤ cross_pair_norm m) :
    cross_pair_norm ((π ^ 2) ^ 16) = 1 / 2 ∧ cross_pair_norm (μ ^ 8 - 2) < 1 / 2 ∧
    (∃ k k', element_in_image_of_embedding k ∧ element_in_image_of_embedding k' ∧ cross_pair_norm (C.z ^ 8 - k * T ^ 8 - k') ≤ cross_pair_norm ((π ^ 2) ^ 28)) ∧
    (∃ j, element_in_image_of_embedding j ∧ cross_pair_norm (C.p - j * C.x * C.z) ≤ cross_pair_norm ((π ^ 2) ^ 24)) ∧ ∃ k k', element_in_image_of_embedding k ∧ element_in_image_of_embedding k' ∧ cross_pair_norm (k - 1) < 1 ∧
      cross_pair_norm (k' ^ 4 - 2) < 1 / 2 ∧ cross_pair_norm (C.x ^ 2 + k * T ^ 2 - k' * C.z) ≤ cross_pair_norm ((π ^ 2) ^ 8) := by
  have := N.dynamical_system; have := N.option_indexed_sequence; have := N.cc; have := N.tuple_x
  have h_homogeneous_dynamics := N.h_homogeneous_dynamics
  have homogeneous_dynamical_system := N.homogeneous_dynamical_system
  have mu_is_nonzero := N.tosolution_structure_valuation_derivation_core.mu_is_nonzero
  have phi_is_nonzero := N.tosolution_structure_valuation_derivation_core.phi_is_nonzero
  have hφ : cross_pair_norm (π ^ 2) < 1 := (congrArg cross_pair_norm (pow_two π)).trans_lt ((valuation_mul_le_left _ _).trans_lt N.hπ)
  obtain ⟨sum_three_permuted_u_equals_one, h0⟩ := eighth_power_expansion μ _ a N.two
  rw [← N.hz] at h0
  obtain ⟨j, multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, hj⟩ : ∃ j, element_in_image_of_embedding j ∧ cross_pair_norm (C.p - j * C.x * C.z) ≤ cross_pair_norm (μ ^ 7) := by
    obtain ⟨g23_has_valuation_one, product_le_exponential⟩ := N.both (m := μ * μ ^ 7) element_in_image_of_embedding.zero_2 element_in_image_of_embedding.zero_2 element_in_image_of_embedding.zero_2 (by
      rw [h0, zero_mul, zero_mul, sub_zero, mul_assoc, ← pow_succ']; exact valuation_mul_le_left _ _)
    exact sp _ _ _ (by cn) (by cn) (by cn) (pow_ne_zero 7 mu_is_nonzero) g23_has_valuation_one product_le_exponential
  obtain ⟨e, k, l, g, L, ce, pair_eliminate, cl, hg, hL, g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold⟩ :=
    N.main_result_special_solution multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 (hj.trans ((congrArg cross_pair_norm (by ring)).trans_le (valuation_mul_le_left (μ ^ 2) (μ ^ 5))))
  have ne : cross_pair_norm e ^ 2 = cross_pair_norm μ := by
    rw [← norm_pow_valuation_derivation_core, ← norm_neg_eq_norm_valuation_derivation_core μ]
    refine valuation_eq_of_sub_lt ?_
    rw [sub_neg_eq_add, norm_neg_eq_norm_valuation_derivation_core]
    refine (product_le_exponential.trans hL).trans_lt (max_lt ((congrArg cross_pair_norm (pow_two μ)).trans_lt (h_homogeneous_dynamics.lower_tail_sup mu_is_nonzero N.hμ)) ?_)
    exact (congrArg cross_pair_norm (by ring)).trans_lt (h_homogeneous_dynamics.lower_tail_sup mu_is_nonzero ((valuation_mul_le_left _ (π ^ 2)).trans_lt hφ))
  have eval_shifted : cross_pair_norm e = cross_pair_norm (π ^ 2) := by
    have a1 : cross_pair_norm (μ * π ^ 2) = cross_pair_norm e ^ 2 * cross_pair_norm (π ^ 2) := by rw [h_homogeneous_dynamics.valuation_mul_nonneg, ne]
    refine real_equality_from_max_bound (x := cross_pair_norm (μ * π ^ 2 + e ^ 3)) (norm_pos_of_ne_zero_valuation_derivation_core fun z => (norm_pos_of_ne_zero_valuation_derivation_core mu_is_nonzero).ne' (by rw [← ne, z, norm_of_zero_valuation_derivation_core]; norm_num))
      (lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [ne, one_pow]; exact N.hμ)) (norm_pos_of_ne_zero_valuation_derivation_core phi_is_nonzero) hφ ?_ (fun z => ?_) fun z => ?_
    · rw [ne, ← norm_pow_valuation_derivation_core, ← norm_pow_valuation_derivation_core, ← (homogeneous_dynamical_system.pow 2).valuation_mul_nonneg]; exact card_le_two_pow_threshold.trans hL
    · rw [← a1] at z ⊢
      exact valuation_eq_of_sub_lt (by rwa [add_sub_cancel_left, norm_pow_valuation_derivation_core])
    · rw [← a1, ← norm_pow_valuation_derivation_core] at z
      rw [← norm_pow_valuation_derivation_core]; exact valuation_eq_of_sub_lt (by rwa [add_sub_cancel_right])
  have nm : cross_pair_norm μ = cross_pair_norm ((π ^ 2) ^ 2) := by rw [← ne, eval_shifted, norm_pow_valuation_derivation_core (π ^ 2)]
  have height_max_height_cardinality_instances : max (cross_pair_norm (μ ^ 2)) (cross_pair_norm ((π ^ 2) ^ 2 * μ)) ≤ cross_pair_norm (((π ^ 2) ^ 2) ^ 2) := by
    rw [(homogeneous_dynamical_system.pow 2).valuation_mul_nonneg, norm_pow_valuation_derivation_core μ, norm_pow_valuation_derivation_core ((π ^ 2) ^ 2), nm, ← pow_two, max_self]
  replace hL := hL.trans height_max_height_cardinality_instances
  obtain ⟨η, rfl, commute_eta_from_a0, -⟩ := homogeneous_dynamical_system.factor_unit_valuation_le eval_shifted.le
  replace commute_eta_from_a0 := commute_eta_from_a0 ce
  have h_bound_60 : cross_pair_norm η = 1 := by
    rw [homogeneous_dynamical_system.valuation_mul_nonneg] at eval_shifted; exact mul_left_cancel₀ (norm_pos_of_ne_zero_valuation_derivation_core phi_is_nonzero).ne' (eval_shifted.trans (mul_one _).symm)
  obtain ⟨u, rfl, curry_pair, -⟩ := (homogeneous_dynamical_system.pow 2).factor_unit_valuation_le nm.le
  replace curry_pair := curry_pair h_homogeneous_dynamics
  obtain ⟨G, rfl, -⟩ := (homogeneous_dynamical_system.pow 2).factor_unit_valuation_le (norm_le_of_pow_norm_le two_ne_zero (g23_has_valuation_one.trans hL))
  obtain ⟨m, rfl, -⟩ := (homogeneous_dynamical_system.pow 2).factor_unit_valuation_le (norm_le_of_pow_norm_le two_ne_zero (N.hn.trans height_max_height_cardinality_instances))
  obtain ⟨i, h4, -⟩ := ((homogeneous_dynamical_system.pow 2).pow 2).factor_unit_valuation_le (product_le_exponential.trans hL)
  obtain ⟨x, hx, -⟩ := ((homogeneous_dynamical_system.pow 2).pow 2).factor_unit_valuation_le (card_le_two_pow_threshold.trans hL)
  replace h4 : η ^ 2 + u = (π ^ 2) ^ 2 * i := mul_left_cancel₀ (pow_ne_zero 2 phi_is_nonzero) (by linear_combination h4)
  replace hx : u + η ^ 3 = π ^ 2 * x := mul_left_cancel₀ (pow_ne_zero 3 phi_is_nonzero) (by linear_combination hx)
  obtain ⟨h, hη, -⟩ := homogeneous_dynamical_system.factor_unit_valuation_le (g := η - 1) (by
    have := valuation_mul_le_left (π ^ 2) (x - π ^ 2 * i)
    rwa [show π ^ 2 * (x - π ^ 2 * i) = η ^ 2 * (η - 1) by linear_combination h4 - hx, (commute_eta_from_a0.pow 2).valuation_mul_nonneg, norm_pow_valuation_derivation_core η, h_bound_60,
      one_pow, one_mul] at this)
  obtain rfl : η = 1 + π ^ 2 * h := by linear_combination hη
  obtain ⟨R, -⟩ := C.red [] trivial
  have uniform_exponent_for_power_equality_in_number_fields : ∀ v, R.ρ v u = 1 := fun v => by
    have := congrArg (R.ρ v) h4
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z N.hπ] at this
    c2 (R.G v).two, this
  have sup_icIci_family : ∀ {y z : unit_ball_subring_valuation_derivation_core K t}, y = 2 * z → (∀ v, R.ρ v z = 0) → cross_pair_norm y < 1 / 2 := fun a1 a2 =>
    ((congrArg cross_pair_norm a1).trans_lt ((element_in_image_of_embedding.unit_of_nat 2).lower_tail_sup C.two_nonzero ((R.ker _).2 a2))).trans_eq C.norm_of_two_eq_half
  obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, c1, s2_computable, hβ⟩ : ∃ product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm, element_in_image_of_embedding product_le_c_m_sq_both_le_m ∧ element_in_image_of_embedding product_le_c_m_sq_one_le_cm ∧ cross_pair_norm (C.z ^ 8 - ((π ^ 2) ^ 2 * u) ^ 8 * product_le_c_m_sq_both_le_m * T ^ 8 -
      (1 + ((π ^ 2) ^ 2 * u) ^ 8 * product_le_c_m_sq_one_le_cm)) ≤ cross_pair_norm ((π ^ 2) ^ 28) := by
    refine ⟨1 + (π ^ 2) ^ 8 * k ^ 4, (1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4), by cn, by cn, ?_⟩
    obtain ⟨B, _, ψ, g1, hψ⟩ := minimal_element_ring_homomorphism_existence ((π ^ 2) ^ 12)
    obtain ⟨W, hW, -⟩ := (homogeneous_dynamical_system.pow 12).factor_unit_valuation_le (hψ (a ^ 8 + (π ^ 2) ^ 8 * a ^ 4 - (1 + (π ^ 2) ^ 8 * k ^ 4) * T ^ 8 -
      ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4))) (by
        have a0 := congrArg ψ N.two
        have a1 := congrArg (fun y => ψ y ^ 4) (show s ^ 2 + T + π ^ 2 * s =
          k * T ^ 2 + l + π ^ 2 * ((1 + π ^ 2 * h) * Q + π ^ 2 * G) by linear_combination hg)
        rw [show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
        generalize (1 + π ^ 2 * h) * Q + π ^ 2 * G = y at a1
        generalize 1 + π ^ 2 * w = z
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
        have two : (2 : B) = 0 := by linear_combination a0 + ψ u ^ 4 * ψ π ^ 8 * g1
        c2 two, ψ π ^ 16 * a1 + ψ y ^ 4 * g1))
    exact (congrArg cross_pair_norm (by linear_combination h0 + ((π ^ 2) ^ 2 * u) ^ 8 * hW)).trans_le
      (valuation_mul_le_left _ (u ^ 8 * (W + (π ^ 2) ^ 8 * u ^ 2 * sum_three_permuted_u_equals_one)))
  have Le_one_valuation_le_one : cross_pair_norm u = 1 := le_antisymm (norm_le_one_valuation_derivation_core _) (le_of_not_gt fun z => one_ne_zero ((uniform_exponent_for_power_equality_in_number_fields R.root).symm.trans (R.z z _)))
  refine ⟨?_, sup_icIci_family (z := u ^ 4 - 1) (by linear_combination -u ^ 4 * N.two) fun v => ?_,
    ⟨_, _, (h_homogeneous_dynamics.pow 8).mul c1, element_in_image_of_embedding.one_2.add ((h_homogeneous_dynamics.pow 8).mul s2_computable), hβ⟩, ?_,
    1 + ((π ^ 2) ^ 2 * u) ^ 2 * (1 + (π ^ 2) ^ 2 * (k + b ^ 2)),
    ((π ^ 2) ^ 2 * u) ^ 2 * ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))), by cn, by cn, ?_, ?_, ?_⟩
  · rw [← C.norm_of_two_eq_half, show (2 : unit_ball_subring_valuation_derivation_core K t) = u ^ 4 * (π ^ 2) ^ 16 by linear_combination N.two, (curry_pair.pow 4).valuation_mul_nonneg, norm_pow_valuation_derivation_core u, Le_one_valuation_le_one,
      one_pow, one_mul]
  · rw [map_sub, map_pow, uniform_exponent_for_power_equality_in_number_fields, map_one, one_pow, sub_self]
  · obtain ⟨W, hW, -⟩ := (homogeneous_dynamical_system.pow 28).factor_unit_valuation_le hβ
    obtain ⟨V, hV, -⟩ := (h_homogeneous_dynamics.pow 7).factor_unit_valuation_le hj
    obtain ⟨g23_has_valuation_one, product_le_exponential⟩ := N.both (m := (π ^ 2) ^ 28) ((h_homogeneous_dynamics.pow 8).mul c1) ((h_homogeneous_dynamics.pow 8).mul s2_computable) multilinear_expansion_multilinear_expansion_and_weighted_bounds_2
      ((congrArg cross_pair_norm (by linear_combination C.p * hW + ((π ^ 2) ^ 2 * u) ^ 8 * (product_le_c_m_sq_both_le_m * T ^ 8 + product_le_c_m_sq_one_le_cm) * hV)).trans_le
        (valuation_mul_le_left _ (W * C.p + (π ^ 2) ^ 2 * u ^ 15 * (product_le_c_m_sq_both_le_m * T ^ 8 + product_le_c_m_sq_one_le_cm) * V)))
    have e : cross_pair_norm ((π ^ 2) ^ 28) = cross_pair_norm ((π ^ 2) ^ 2 * u * (π ^ 2) ^ 26) := by
      rw [show (π ^ 2) ^ 2 * u * (π ^ 2) ^ 26 = u * (π ^ 2) ^ 28 by ring, curry_pair.valuation_mul_nonneg, Le_one_valuation_le_one, one_mul]
    obtain ⟨j', gamma_symplectic_properties, hj'⟩ := sp _ _ _ (by cn) (by cn) (by cn) (pow_ne_zero 26 phi_is_nonzero) (g23_has_valuation_one.trans e.le) (product_le_exponential.trans e.le)
    exact ⟨j', gamma_symplectic_properties, hj'.trans ((congrArg cross_pair_norm (by ring)).trans_le (valuation_mul_le_left ((π ^ 2) ^ 24) ((π ^ 2) ^ 2)))⟩
  · rw [add_sub_cancel_left, pow_two ((π ^ 2) ^ 2 * u), mul_assoc]; exact (valuation_mul_le_left _ _).trans_lt N.hμ
  · have a1 : ∀ v, R.ρ v ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))) = 1 := fun v => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z N.hπ]; ring
    generalize (1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w)) = y at a1
    exact sup_icIci_family (z := u ^ 4 * y ^ 4 - 1) (by linear_combination -u ^ 4 * y ^ 4 * N.two) fun v => by
      rw [map_sub, map_mul, map_pow, map_pow, uniform_exponent_for_power_equality_in_number_fields, a1, map_one]; ring
  · obtain ⟨B, _, ψ, g1, hψ⟩ := minimal_element_ring_homomorphism_existence ((π ^ 2) ^ 8)
    refine hψ _ ?_
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ hg
    have a2 := congrArg ψ N.hr
    have a3 := congrArg ψ h4
    have a_le_t_minus_invR_times_J_with_Q := congrArg ψ N.ha
    have ackermann_bound_by_A := congrArg ψ N.hd
    rw [N.hx, N.hz]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A ⊢
    exact algebraic_identity_mod_p4 (by rw [a0, g1, mul_zero]) a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A g1

end bounded_height_framework.valuation_derivation_core
