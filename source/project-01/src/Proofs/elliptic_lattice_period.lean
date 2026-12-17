import Mathlib
import Proofs.period_pair_lattice_map
import Proofs.elliptic_lattice_period_2
import Proofs.galois_elliptic_invariants
import Proofs.cm_algebraic_invariants
import Proofs.j_invariant_elliptic_curve
import Proofs.weierstrass_j_invariant_lattice
import Proofs.complex_embedding_extension
import Proofs.group_property_instance
import Proofs.period_pair_lattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.elliptic_curve_lattice_period

open WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U

noncomputable section

def finite_index_full_lattice (τ : ℂ) (hτ : τ ∈ upper_half_plane_abc_analytic_foundation) : PeriodPair :=
  elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ (by simpa using (show 0 < τ.im from hτ))

theorem lattice_iff_integer_combination (τ : ℂ) (hτ : τ ∈ upper_half_plane_abc_analytic_foundation) (z : ℂ) :
    z ∈ (finite_index_full_lattice τ hτ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + (n : ℂ) * τ = z := by
  rw [PeriodPair.mem_lattice]
  show (∃ m n : ℤ, (m : ℂ) * 1 + (n : ℂ) * τ = z) ↔ _
  simp only [mul_one]

theorem lattice_independence (τ : ℂ) (hτ : τ ∈ upper_half_plane_abc_analytic_foundation) (x y : ℤ) (h : (x : ℂ) + (y : ℂ) * τ = 0) :
    x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
      zero_mul, zero_add, Complex.zero_im, add_zero] at hasFDeriv_im_of_hasDerivAt
    have hτ' : 0 < τ.im := hτ
    rcases mul_eq_zero.mp hasFDeriv_im_of_hasDerivAt with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ'.ne'
  subst hy
  refine ⟨?_, rfl⟩
  simpa using h

theorem lattice_closed_under_integer_mult (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) : (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem equal_weierstrass_implies_lattice_difference (l : ℂ) (L : PeriodPair) (h : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l) (a b : ℂ)
    (e : period_pair_point L l a = period_pair_point L l b) : a - b ∈ L.lattice := by
  obtain ⟨height_sum_bound_root_of_unity_height, existence_of_differentiable_determinant_function, -⟩ := isomorphism_additive_surjective_kernel_lattice l L h
  rw [← existence_of_differentiable_determinant_function]
  have := height_sum_bound_root_of_unity_height (a - b) b
  rw [sub_add_cancel, e] at this
  exact add_right_cancel (this.symm.trans (zero_add _).symm)

theorem cast_commutes_with_smul {l m : ℂ} (h : m = l) (P : (elliptic_torsion_conjecture.augmented_label m).toAffine.Point) (k : ℤ) :
    cast (congrArg (fun m : ℂ => (elliptic_torsion_conjecture.augmented_label m).toAffine.Point) h) (k • P) =
      k • cast (congrArg (fun m : ℂ => (elliptic_torsion_conjecture.augmented_label m).toAffine.Point) h) P := by
  subst h
  rfl

theorem ring_hom_commutes_with_smul (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point)
    (k : ℤ) : ring_hom_fixed_point_map σ l h (k • P) = k • ring_hom_fixed_point_map σ l h P := by
  unfold ring_hom_fixed_point_map
  rw [map_zsmul]
  exact cast_commutes_with_smul h _ k

theorem quadratic_constant_positive (τ : ℂ) (hτ : τ ∈ upper_half_plane_abc_analytic_foundation) (a b c : ℤ) (ha : 0 < a)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : 0 < c := by
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hq
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im hq
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
    Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  have hy : 0 < τ.im := hτ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (b : ℝ) = -2 * a * τ.re := by
    have e : ((b : ℝ) + 2 * a * τ.re) * τ.im = 0 := by linear_combination hasFDeriv_im_of_hasDerivAt
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · exact absurd e hy.ne'
  rw [hb] at hasFDeriv_re_of_hasDerivAt
  have hc : (c : ℝ) = a * τ.re ^ 2 + a * τ.im ^ 2 := by linear_combination hasFDeriv_re_of_hasDerivAt
  have : (0 : ℝ) < c := by
    rw [hc]
    nlinarith [mul_nonneg ha'.le (sq_nonneg τ.re), mul_pos ha' (mul_pos hy hy)]
  exact_mod_cast this

theorem coprime_divisibility (a n b c : ℤ) (ha : a ≠ 0) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hb : a ∣ n * b) (hc : a ∣ n * c) : a ∣ n := by
  obtain ⟨g, a', n', hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left n ha)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have co_intertwining : IsCoprime a' n' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hb' : a' ∣ n' * b := by
    have : a' * g ∣ (n' * b) * g := by rw [show n' * g * b = n' * b * g by ring] at hb; exact hb
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hc' : a' ∣ n' * c := by
    have : a' * g ∣ (n' * c) * g := by rw [show n' * g * c = n' * c * g by ring] at hc; exact hc
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hu := hp a' (dvd_mul_right a' g) (co_intertwining.dvd_of_dvd_mul_left hb')
    (co_intertwining.dvd_of_dvd_mul_left hc')
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · subst h1
    exact ⟨n', by ring⟩
  · subst h1
    exact ⟨-n', by ring⟩

section Core

variable (τ : ℂ) (hτ : τ ∈ upper_half_plane_abc_analytic_foundation) (s : ℂ) (hs : s ≠ 0) (a b c : ℤ)

theorem divisibility_from_lattice_membership (ha : 0 < a) (t : ℤ) (h : (t : ℂ) * (s / a) ∈ (scaled_period_pair_elliptic_curve_lattice_period (finite_index_full_lattice τ hτ) s hs).lattice) :
    a ∣ t := by
  rw [scaled_lattice_membership_elliptic_curve_lattice_period, lattice_iff_integer_combination] at h
  obtain ⟨m, n, e⟩ := h
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e' : ((a * m - t : ℤ) : ℂ) + ((a * n : ℤ) : ℂ) * τ = 0 := by
    have : s⁻¹ * ((t : ℂ) * (s / a)) = (t : ℂ) / a := by field_simp
    rw [this] at e
    push_cast
    field_simp at e
    linear_combination e
  obtain ⟨h1, -⟩ := lattice_independence τ hτ _ _ e'
  exact ⟨m, by linarith⟩

theorem lattice_reduction_modulo_s_over_a (ha : 0 < a) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) (z : ℂ)
    (h1 : (a : ℂ) * z ∈ (scaled_period_pair_elliptic_curve_lattice_period (finite_index_full_lattice τ hτ) s hs).lattice)
    (h2 : ((a : ℂ) * τ) * z ∈ (scaled_period_pair_elliptic_curve_lattice_period (finite_index_full_lattice τ hτ) s hs).lattice) :
    ∃ k : ℤ, z - (k : ℂ) * (s / a) ∈ (scaled_period_pair_elliptic_curve_lattice_period (finite_index_full_lattice τ hτ) s hs).lattice := by
  rw [scaled_lattice_membership_elliptic_curve_lattice_period, lattice_iff_integer_combination] at h1 h2
  obtain ⟨m, n, hmn⟩ := h1
  obtain ⟨rho_inv_mul_eq_one, real_combined_power_bound, h_shift_two_3⟩ := h2
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : ((a * rho_inv_mul_eq_one + n * c : ℤ) : ℂ) + ((a * real_combined_power_bound - a * m + n * b : ℤ) : ℂ) * τ = 0 := by
    push_cast
    linear_combination (a : ℂ) * h_shift_two_3 - (a : ℂ) * τ * hmn + (n : ℂ) * hq
  obtain ⟨e1, e2⟩ := lattice_independence τ hτ _ _ e
  have hd : a ∣ n := coprime_divisibility a n b c ha.ne' hp ⟨m - real_combined_power_bound, by linarith⟩ ⟨-rho_inv_mul_eq_one, by linarith⟩
  obtain ⟨n', rfl⟩ := hd
  refine ⟨m, ?_⟩
  rw [scaled_lattice_membership_elliptic_curve_lattice_period, lattice_iff_integer_combination]
  refine ⟨0, n', ?_⟩
  push_cast at hmn ⊢
  have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  have h_idempotent_8 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
  rw [div_eq_mul_inv]
  linear_combination (a : ℂ)⁻¹ * hmn + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n' : ℂ) * τ) * h_idempotent_8

end Core

theorem lattice_equality_from_cross_relations (L M M'' : PeriodPair) (u witt_vector_generator_root_height_bounds_3_2 : ℂ) (hM : lattice_congruence_mod L M u) (h_congruence_mm : lattice_congruence_mod L M'' witt_vector_generator_root_height_bounds_3_2)
    (var_index_eq x0 : ℤ) (h1 : witt_vector_generator_root_height_bounds_3_2 - (var_index_eq : ℂ) * u ∈ L.lattice) (h2 : u - (x0 : ℂ) * witt_vector_generator_root_height_bounds_3_2 ∈ L.lattice) :
    M''.lattice = M.lattice := by
  ext z
  rw [h_congruence_mm z, hM z]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k * var_index_eq, ?_⟩
    have e : z - ((k * var_index_eq : ℤ) : ℂ) * u = (z - (k : ℂ) * witt_vector_generator_root_height_bounds_3_2) + (k : ℂ) * (witt_vector_generator_root_height_bounds_3_2 - (var_index_eq : ℂ) * u) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (lattice_closed_under_integer_mult L k h1)
  · rintro ⟨k, hk⟩
    refine ⟨k * x0, ?_⟩
    have e : z - ((k * x0 : ℤ) : ℂ) * witt_vector_generator_root_height_bounds_3_2 = (z - (k : ℂ) * u) + (k : ℂ) * (u - (x0 : ℂ) * witt_vector_generator_root_height_bounds_3_2) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (lattice_closed_under_integer_mult L k h2)

theorem existence_of_integer_witness (L : PeriodPair) (u witt_vector_generator_root_height_bounds_3_2 : ℂ) (a var_index_eq : ℤ) (ha : 0 < a)
    (transition_matrix_existence : witt_vector_generator_root_height_bounds_3_2 - (var_index_eq : ℂ) * u ∈ L.lattice) (hau : (a : ℂ) * u ∈ L.lattice)
    (hinj : ∀ t : ℤ, (t : ℂ) * witt_vector_generator_root_height_bounds_3_2 ∈ L.lattice → (t : ℂ) * u ∈ L.lattice)
    (add_order_eq_n_2 : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t) :
    ∃ x0 : ℤ, u - (x0 : ℂ) * witt_vector_generator_root_height_bounds_3_2 ∈ L.lattice := by
  obtain ⟨g, k', a', hg, hcop, hk, ha'⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right var_index_eq ha.ne')
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have h_a_ne_zero : a' ≠ 0 := by
    rintro rfl
    simp at ha'
    omega
  have h3 : (a' : ℂ) * witt_vector_generator_root_height_bounds_3_2 ∈ L.lattice := by
    have e : (a' : ℂ) * witt_vector_generator_root_height_bounds_3_2 = (a' : ℂ) * (witt_vector_generator_root_height_bounds_3_2 - (var_index_eq : ℂ) * u) + (k' : ℂ) * ((a : ℂ) * u) := by
      rw [hk, ha']
      push_cast
      ring
    rw [e]
    exact add_mem (lattice_closed_under_integer_mult L a' transition_matrix_existence) (lattice_closed_under_integer_mult L k' hau)
  have hd := add_order_eq_n_2 a' (hinj a' h3)
  have hg1 : (g : ℤ) = 1 := by
    rw [ha'] at hd
    have : a' * (g : ℤ) ∣ a' * 1 := by simpa using hd
    have h1 : (g : ℤ) ∣ 1 := (mul_dvd_mul_iff_left h_a_ne_zero).mp this
    have h2 : (0 : ℤ) < g := by exact_mod_cast hg
    exact Int.eq_one_of_dvd_one h2.le h1
  rw [hg1, mul_one] at hk ha'
  subst hk
  subst ha'
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  refine ⟨x, ?_⟩
  have e : u - (x : ℂ) * witt_vector_generator_root_height_bounds_3_2 = (-(x : ℂ)) * (witt_vector_generator_root_height_bounds_3_2 - (var_index_eq : ℂ) * u) + (y : ℂ) * ((a : ℂ) * u) := by
    have : (x : ℂ) * var_index_eq + (y : ℂ) * a = 1 := by exact_mod_cast hxy
    linear_combination (-u) * this
  rw [e]
  have := lattice_closed_under_integer_mult L (-x) transition_matrix_existence
  push_cast at this
  exact add_mem this (lattice_closed_under_integer_mult L y hau)

end

end abc_analytic_foundation.G.elliptic_curve_lattice_period

namespace abc_analytic_foundation.G.elliptic_curve_lattice_period

open WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U

noncomputable section

theorem quadratic_period_field_extension_main_result : quadratic_period_field_extension := by
  intro F hF τ a b c hτ ha hp hq h_remaining_7
  obtain ⟨l, h_last_bound_2, l_ne_one, hjl, weighted_summable_submodule, h_weighted_summable_2, h_invariant_field, spectrum_map_composition, h_last_component_38⟩ := j_invariant_field_extension_global F hF (upper_half_part τ) h_remaining_7
  set r : ℂ := 2 * (a : ℂ) * τ + b with hr
  have norm_inv_two_real_le_one : r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    rw [hr]
    push_cast
    linear_combination (4 * (a : ℂ)) * hq
  have r_sq_in_module : r ^ 2 ∈ weighted_summable_submodule := by
    rw [norm_inv_two_real_le_one]
    exact intCast_mem weighted_summable_submodule _
  obtain ⟨zmod_two, h_group_prop, obtained_property, zmod_two_2, group_prop_last⟩ := group_property_instance weighted_summable_submodule spectrum_map_composition r r_sq_in_module
  have a_tau_in_zmod2 : (a : ℂ) * τ ∈ zmod_two := by
    have e : (a : ℂ) * τ = (r - (b : ℂ)) * ((2 : ℤ) : ℂ)⁻¹ := by
      rw [hr]
      push_cast
      ring
    rw [e]
    exact mul_mem (sub_mem obtained_property (intCast_mem zmod_two b)) (inv_mem (intCast_mem zmod_two 2))
  have h_l_in_zmod2 : l ∈ zmod_two := h_group_prop h_invariant_field
  obtain ⟨h_zero_smul, -, u_modular_property⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.u_modular_parametrization_property_theorem l h_last_bound_2 l_ne_one
  obtain ⟨hJ1, hJ2, modular_estimates⟩ := abc_analytic_foundation.J.j_invariant_lattice_correspondence_result_hecke_relation_j_invariant.2.1
  have h_j_invariant_eq : abc_analytic_foundation.P.j_invariant_from_period_pair (finite_index_full_lattice τ hτ) = abc_analytic_foundation.P.j_invariant_from_period_pair h_zero_smul := by
    rw [hJ2 h_zero_smul l u_modular_property, hjl, hJ1 (finite_index_full_lattice τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show upper_half_part (τ / 1) = upper_half_part τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := modular_estimates _ _ h_j_invariant_eq
  set L := scaled_period_pair_elliptic_curve_lattice_period (finite_index_full_lattice τ hτ) s hs with hL
  have lattice_eq : L.lattice = h_zero_smul.lattice := by
    ext z
    rw [scaled_lattice_membership_elliptic_curve_lattice_period]
    constructor
    · intro h
      have : z ∈ (h_zero_smul.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (h_zero_smul.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (finite_index_full_lattice τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  have shifted_poly_eq : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l := by
    obtain ⟨e2, phi_preserves_sum_condition⟩ := g_eq_of_range_eq L h_zero_smul lattice_eq
    unfold elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial
    rw [e2, phi_preserves_sum_condition]
    exact u_modular_property
  set β : ℂ := (a : ℂ) * τ with hβ
  have g_nonzero_tau : 0 < τ.im := hτ
  have h_beta_bounded : β ∈ upper_half_plane_abc_analytic_foundation := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * τ).im = (a : ℝ) * τ.im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) g_nonzero_tau
  have beta_ne_zero : β ≠ 0 := by
    intro h0
    have : β.im = 0 := by rw [h0]; simp
    exact absurd this (ne_of_gt h_beta_bounded)
  have hc := quadratic_constant_positive τ hτ a b c ha hq
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![0, a; -c, -b] with hg
  have integer_primitive : abc_analytic_foundation.J.is_primitive_matrix g := by
    intro d hd
    have height_zero_one_bound := hd 0 1
    have eval_sum_result := hd 1 0
    have hd_one_one := hd 1 1
    simp [hg] at height_zero_one_bound eval_sum_result hd_one_one
    exact hp d height_zero_one_bound hd_one_one eval_sum_result
  have h_det_pos_2 : 0 < g.det := by
    rw [hg, Matrix.det_fin_two_of]
    nlinarith
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (a : ℂ) * τ * (s * 1) = ((0 : ℤ) : ℂ) * (s * 1) + (a : ℂ) * (s * τ)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (a : ℂ) * τ * (s * τ) = ((-c : ℤ) : ℂ) * (s * 1) + ((-b : ℤ) : ℂ) * (s * τ)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := group_property_period_pair_lattice L β g integer_primitive h_det_pos_2 hb1 hb2
  have h_lattice_closed_2 : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have h_beta_w_in_lattice : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := galois_lattice_scalar_compat_under_hG divisor_count_is_subpolynomial zmod_two l β h_l_in_zmod2 a_tau_in_zmod2 beta_ne_zero L shifted_poly_eq h_lattice_closed_2 w hw
  set u : ℂ := s / a with hu
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set N : ℕ := a.toNat with hN
  have norm_eq_a : (N : ℂ) = (a : ℂ) := by
    have : ((N : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha.le
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
  have valuation_bound_submodule : 0 < N := by omega
  have hau : (a : ℂ) * u ∈ L.lattice := by
    have e : (a : ℂ) * u = L.ω₁ := by
      show (a : ℂ) * (s / a) = s * 1
      field_simp
    rw [e]
    exact L.ω₁_mem_lattice
  have h_nu_in_lattice : (N : ℂ) * u ∈ L.lattice := by rw [norm_eq_a]; exact hau
  have h_lattice_mem_2 : β * u ∈ L.lattice := by
    have e : β * u = L.ω₂ := by
      show (a : ℂ) * τ * (s / a) = s * τ
      field_simp
    rw [e]
    exact L.ω₂_mem_lattice
  obtain ⟨M, hM⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_existence_2.lattice_extension_by_element L u N valuation_bound_submodule h_nu_in_lattice
  have hfix : ∀ σ : ℂ →+* ℂ, (∀ z ∈ zmod_two, σ z = z) → σ (abc_analytic_foundation.P.j_invariant_from_period_pair M) = abc_analytic_foundation.P.j_invariant_from_period_pair M := by
    intro σ sigma_2
    have h_sigma_fix_2 : σ l = l := sigma_2 l h_l_in_zmod2
    have shifted_poly_eq_f : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (σ l)) = elliptic_torsion_conjecture.f (σ l) := by rw [h_sigma_fix_2]; exact shifted_poly_eq
    obtain ⟨height_sum_bound_root_of_unity_height, existence_of_differentiable_determinant_function, -⟩ := isomorphism_additive_surjective_kernel_lattice l L shifted_poly_eq
    obtain ⟨-, additive_surjective_kernel_lattice, h_kernel_lattice⟩ := isomorphism_additive_surjective_kernel_lattice (σ l) L shifted_poly_eq_f
    obtain ⟨witt_vector_generator_root_height_bounds_3_2, hu3⟩ := h_kernel_lattice (eval_map_C_id σ l (period_pair_point L l u))
    have h_ring_hom_fixed_pt : ring_hom_fixed_point_map σ l h_sigma_fix_2 (period_pair_point L l u) = period_pair_point L l witt_vector_generator_root_height_bounds_3_2 := ring_hom_commutes_map σ l h_sigma_fix_2 L _ witt_vector_generator_root_height_bounds_3_2 hu3.symm
    obtain ⟨j, hj⟩ := (hw u).1 h_lattice_mem_2
    have h_period_pair_eq_2 : period_pair_point L l u = j • period_pair_point L l w := by
      have e : u = (j : ℂ) * w + (u - (j : ℂ) * w) := by ring
      rw [e, height_sum_bound_root_of_unity_height, map_int_scalar_mul l L shifted_poly_eq, (existence_of_differentiable_determinant_function _).2 hj, add_zero]
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.mp (hcyc σ sigma_2)
    have h_period_pair_eq : period_pair_point L l witt_vector_generator_root_height_bounds_3_2 = period_pair_point L l (((j * i : ℤ) : ℂ) * w) := by
      rw [← h_ring_hom_fixed_pt, h_period_pair_eq_2, ring_hom_commutes_with_smul, ← hi, smul_smul]
      exact (map_int_scalar_mul l L shifted_poly_eq (j * i) w).symm
    have h_preserves_subtraction := equal_weierstrass_implies_lattice_difference l L shifted_poly_eq _ _ h_period_pair_eq
    have h_beta_in_lattice : β * witt_vector_generator_root_height_bounds_3_2 ∈ L.lattice := by
      have e : β * witt_vector_generator_root_height_bounds_3_2 = β * (witt_vector_generator_root_height_bounds_3_2 - ((j * i : ℤ) : ℂ) * w) + ((j * i : ℤ) : ℂ) * (β * w) := by ring
      rw [e]
      exact add_mem (h_lattice_closed_2 _ h_preserves_subtraction) (lattice_closed_under_integer_mult L _ h_beta_w_in_lattice)
    have n_witt_in_lattice : (N : ℂ) * witt_vector_generator_root_height_bounds_3_2 ∈ L.lattice := by
      rw [← additive_surjective_kernel_lattice, map_nat_scalar_mul (σ l) L shifted_poly_eq_f N witt_vector_generator_root_height_bounds_3_2, hu3, ← map_nsmul, ← map_nat_scalar_mul l L shifted_poly_eq N u,
        (existence_of_differentiable_determinant_function _).2 h_nu_in_lattice, map_zero]
    have h_in_lattice : (a : ℂ) * witt_vector_generator_root_height_bounds_3_2 ∈ L.lattice := by rw [← norm_eq_a]; exact n_witt_in_lattice
    obtain ⟨var_index_eq, transition_matrix_existence⟩ := lattice_reduction_modulo_s_over_a τ hτ s hs a b c ha hp hq witt_vector_generator_root_height_bounds_3_2 h_in_lattice h_beta_in_lattice
    have hinj : ∀ t : ℤ, (t : ℂ) * witt_vector_generator_root_height_bounds_3_2 ∈ L.lattice → (t : ℂ) * u ∈ L.lattice := by
      intro t ht
      rw [← existence_of_differentiable_determinant_function]
      apply ring_hom_point_map_injective σ l
      rw [map_zero, map_int_scalar_mul l L shifted_poly_eq t u, map_zsmul, ← hu3, ← map_int_scalar_mul (σ l) L shifted_poly_eq_f,
        (additive_surjective_kernel_lattice _).2 ht]
    have add_order_eq_n_2 : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t := fun t ht => divisibility_from_lattice_membership τ hτ s hs a ha t ht
    obtain ⟨x0, hx0⟩ := existence_of_integer_witness L u witt_vector_generator_root_height_bounds_3_2 a var_index_eq ha transition_matrix_existence hau hinj add_order_eq_n_2
    obtain ⟨M'', h_congruence_mm⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_existence_2.lattice_extension_by_element L witt_vector_generator_root_height_bounds_3_2 N valuation_bound_submodule n_witt_in_lattice
    obtain ⟨e2, phi_preserves_sum_condition⟩ := divisor_count_is_subpolynomial σ l L L shifted_poly_eq shifted_poly_eq_f u N valuation_bound_submodule h_nu_in_lattice M hM witt_vector_generator_root_height_bounds_3_2 hu3 M'' h_congruence_mm
    have h_det_bound := lattice_equality_from_cross_relations L M M'' u witt_vector_generator_root_height_bounds_3_2 hM h_congruence_mm var_index_eq x0 transition_matrix_existence hx0
    obtain ⟨f2, pair_three_eq_not⟩ := g_eq_of_range_eq M'' M h_det_bound
    have h2' : σ M.g₂ = M.g₂ := by rw [← e2, f2]
    have h_g3_fixed : σ M.g₃ = M.g₃ := by rw [← phi_preserves_sum_condition, pair_three_eq_not]
    unfold abc_analytic_foundation.P.j_invariant_from_period_pair
    simp [map_div₀, h2', h_g3_fixed, map_ofNat]
  have h_j_invariant_2 : abc_analytic_foundation.P.j_invariant_from_period_pair M = upper_half_part ((a : ℂ) * τ) := by
    have hsa : s / a ≠ 0 := div_ne_zero hs ha0
    set M0 := scaled_period_pair_elliptic_curve_lattice_period (finite_index_full_lattice β h_beta_bounded) (s / a) hsa with omega1_relation
    have h_lattice_eq : M.lattice = M0.lattice := by
      ext z
      rw [hM z, scaled_lattice_membership_elliptic_curve_lattice_period, lattice_iff_integer_combination]
      constructor
      · rintro ⟨k, hk⟩
        rw [scaled_lattice_membership_elliptic_curve_lattice_period, lattice_iff_integer_combination] at hk
        obtain ⟨m, n, e⟩ := hk
        refine ⟨k + a * m, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have h_idempotent_8 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [hu, div_eq_mul_inv] at e
        rw [inv_div, div_eq_mul_inv, hβ]
        push_cast
        linear_combination (a : ℂ) * e + (-(k : ℂ) * ((a : ℂ) * (a : ℂ)⁻¹)) * hss + (-(k : ℂ)) * h_idempotent_8
      · rintro ⟨m, n, e⟩
        refine ⟨m, ?_⟩
        rw [scaled_lattice_membership_elliptic_curve_lattice_period, lattice_iff_integer_combination]
        refine ⟨0, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have h_idempotent_8 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [inv_div, div_eq_mul_inv, hβ] at e
        rw [hu, div_eq_mul_inv]
        push_cast
        linear_combination (a : ℂ)⁻¹ * e + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n : ℂ) * τ) * h_idempotent_8
    have log_height_rational_bound : M0.ω₂ / M0.ω₁ = (a : ℂ) * τ := by
      show s / a * β / (s / a * 1) = (a : ℂ) * τ
      rw [hβ]
      field_simp
    obtain ⟨f2, pair_three_eq_not⟩ := g_eq_of_range_eq M M0 h_lattice_eq
    have : abc_analytic_foundation.P.j_invariant_from_period_pair M = abc_analytic_foundation.P.j_invariant_from_period_pair M0 := by
      unfold abc_analytic_foundation.P.j_invariant_from_period_pair
      rw [f2, pair_three_eq_not]
    rw [this, hJ1 M0 (by rw [log_height_rational_bound]; exact h_beta_bounded), log_height_rational_bound]
  have alg_is_alg : IsAlgebraic ℚ l := by
    have h1 : IsAlgebraic ℚ (⟨l, h_invariant_field⟩ : weighted_summable_submodule) := Algebra.IsAlgebraic.isAlgebraic _
    exact (IntermediateField.isAlgebraic_iff).mp h1
  obtain ⟨mv_polynomial_evaluation_identity, h_diag_result⟩ := diagonalization_step_result l L alg_is_alg shifted_poly_eq u N valuation_bound_submodule h_nu_in_lattice M hM
  have h_j_invariant_algebraic : IsAlgebraic ℚ (abc_analytic_foundation.P.j_invariant_from_period_pair M) := by
    rw [← mem_algebraicClosure_iff] at mv_polynomial_evaluation_identity h_diag_result ⊢
    unfold abc_analytic_foundation.P.j_invariant_from_period_pair
    refine div_mem (mul_mem ?_ (pow_mem mv_polynomial_evaluation_identity 3)) (sub_mem (pow_mem mv_polynomial_evaluation_identity 3) (mul_mem ?_ (pow_mem h_diag_result 2)))
    · have := natCast_mem (algebraicClosure ℚ ℂ) 1728
      simp
    · have := natCast_mem (algebraicClosure ℚ ℂ) 27
      simp
  have j_invariant_alg : IsAlgebraic zmod_two (abc_analytic_foundation.P.j_invariant_from_period_pair M) := h_j_invariant_algebraic.tower_top zmod_two
  obtain ⟨y, hy⟩ := abc_analytic_foundation.C.g_at_zero_equals_zero_from_conjunction_dup.2 zmod_two (abc_analytic_foundation.P.j_invariant_from_period_pair M) j_invariant_alg
    (fun σ' => hfix σ'.toRingHom (fun z hz => σ'.commutes ⟨z, hz⟩))
  refine ⟨zmod_two, le_trans h_weighted_summable_2 h_group_prop, zmod_two_2, by omega, ?_, r, obtained_property, norm_inv_two_real_le_one⟩
  rw [← h_j_invariant_2, ← hy]
  exact y.2

end

end abc_analytic_foundation.G.elliptic_curve_lattice_period

namespace abc_analytic_foundation.G

theorem quadratic_period_field_extension_alt_namespace : quadratic_period_field_extension := elliptic_curve_lattice_period.quadratic_period_field_extension_main_result

end abc_analytic_foundation.G
