import Proofs.graded_direct_sum_decomp

noncomputable section

open DirectSum HomogeneousLocalization bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.graded_ring_localization

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : auxiliary_polynomial_system_height_bound_transcendence k K)

lemma is_unit_localization_map_of_nonzero {f : graded_direct_sum_type Y} (h0 : gen_element_of_index_schanuel_main_existence Y f ≠ 0) (s : Submonoid.powers f) :
    IsUnit ((gen_element_of_index_schanuel_main_existence Y).toRingHom s) := by
  obtain ⟨_, n, rfl⟩ := s
  simpa using ((IsUnit.mk0 _ h0).pow n)

def to_polynomial {f : graded_direct_sum_type Y} (h0 : gen_element_of_index_schanuel_main_existence Y f ≠ 0) : Away (limit_value_degree_bound Y) f →+* K :=
  (IsLocalization.lift (M := Submonoid.powers f) (S := Localization.Away f)
    (is_unit_localization_map_of_nonzero Y h0)).comp (algebraMap (Away (limit_value_degree_bound Y) f) (Localization.Away f))

lemma away_to_field_hom_mk_formula {f : graded_direct_sum_type Y} {m : ℕ} (hf : f ∈ limit_value_degree_bound Y m) (h0 : gen_element_of_index_schanuel_main_existence Y f ≠ 0) (n : ℕ) (a : graded_direct_sum_type Y)
    (ha : a ∈ limit_value_degree_bound Y (n • m)) :
    to_polynomial Y h0 (Away.mk (limit_value_degree_bound Y) hf n a ha) = gen_element_of_index_schanuel_main_existence Y a / gen_element_of_index_schanuel_main_existence Y f ^ n := by
  rw [eq_div_iff (pow_ne_zero _ h0)]
  have e : (algebraMap (Away (limit_value_degree_bound Y) f) (Localization.Away f)) (Away.mk (limit_value_degree_bound Y) hf n a ha) =
      IsLocalization.mk' (Localization.Away f) a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := by
    rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  have h := (IsLocalization.lift_mk'_spec (S := Localization.Away f) (is_unit_localization_map_of_nonzero Y h0) a
    (to_polynomial Y h0 (Away.mk (limit_value_degree_bound Y) hf n a ha)) ⟨f ^ n, n, rfl⟩).mp
      (by rw [to_polynomial, RingHom.comp_apply, e])
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow] at h
  rw [h, mul_comm]

lemma away_to_field_hom_injective {f : graded_direct_sum_type Y} {m : ℕ} (hf : f ∈ limit_value_degree_bound Y m) (h0 : gen_element_of_index_schanuel_main_existence Y f ≠ 0) :
    Function.Injective (to_polynomial Y h0) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (limit_value_degree_bound Y) hf y
  rw [away_to_field_hom_mk_formula, div_eq_zero_iff, or_iff_left (pow_ne_zero _ h0)] at hy
  have : a = 0 := graded_algebra_map_injective_on_component Y ha hy
  subst this
  ext
  simp [Localization.mk_zero]

lemma away_map_compat {f g x : graded_direct_sum_type Y} {m m' : ℕ} (hf : f ∈ limit_value_degree_bound Y m) (hg : g ∈ limit_value_degree_bound Y m')
    (hx : x = f * g) (h0 : gen_element_of_index_schanuel_main_existence Y f ≠ 0) (hx0 : gen_element_of_index_schanuel_main_existence Y x ≠ 0) :
    (to_polynomial Y hx0).comp (awayMap (limit_value_degree_bound Y) hg hx) = to_polynomial Y h0 := by
  have hg0 : gen_element_of_index_schanuel_main_existence Y g ≠ 0 := by
    rw [hx, map_mul] at hx0
    exact right_ne_zero_of_mul hx0
  ext y
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (limit_value_degree_bound Y) hf y
  rw [RingHom.comp_apply, awayMap_mk, away_to_field_hom_mk_formula, away_to_field_hom_mk_formula, hx]
  simp only [map_mul, map_pow]
  field_simp
  ring

lemma div_x_b_mem_fractional_ideal (b : Fin (Y.M + 1)) {v : K} (frame_derivative_formula : v ∈ span_of_y Y) : v / Y.x b ∈ Y.local_deriv_bound b := by
  induction frame_derivative_formula using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | smul c _ _ h =>
    rw [smul_div_assoc]
    exact Subalgebra.smul_mem _ h c

lemma div_power_in_localization (b : Fin (Y.M + 1)) {n : ℕ} {v : K} (frame_derivative_formula : v ∈ span_of_y Y ^ n) :
    v / Y.x b ^ n ∈ Y.local_deriv_bound b := by
  induction frame_derivative_formula using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add _ _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | mem_mul w hw i v _ h =>
    rw [pow_succ', mul_div_mul_comm]
    exact mul_mem (div_x_b_mem_fractional_ideal Y b hw) h

lemma x_b_nonzero (b : Fin (Y.M + 1)) : gen_element_of_index_schanuel_main_existence Y (mv_polynomial_var_image Y b) ≠ 0 := by
  rw [graded_map_embedded_generator]
  exact Y.x_ne b

abbrev away_to_function_field_ring_hom (b : Fin (Y.M + 1)) : Away (limit_value_degree_bound Y) (mv_polynomial_var_image Y b) →+* K :=
  to_polynomial Y (x_b_nonzero Y b)

lemma away_ring_hom_at_b_maps_into_fractional_ideal (b : Fin (Y.M + 1)) (y : Away (limit_value_degree_bound Y) (mv_polynomial_var_image Y b)) :
    away_to_function_field_ring_hom Y b y ∈ Y.local_deriv_bound b := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (limit_value_degree_bound Y) (xi_l_in_extended_set Y b) y
  rw [away_to_field_hom_mk_formula, graded_map_embedded_generator]
  obtain ⟨v, rfl⟩ := exists_direct_sum_of_mem_degree_component Y (show a ∈ limit_value_degree_bound Y n by simpa using ha)
  rw [graded_algebra_map_of_component]
  exact div_power_in_localization Y b v.2

lemma away_ring_hom_at_b_on_generator (b i : Fin (Y.M + 1)) :
    away_to_function_field_ring_hom Y b (Away.mk (limit_value_degree_bound Y) (xi_l_in_extended_set Y b) 1 (mv_polynomial_var_image Y i) (by simpa using xi_l_in_extended_set Y i)) =
      Y.x i / Y.x b := by
  rw [away_to_field_hom_mk_formula, graded_map_embedded_generator, graded_map_embedded_generator, pow_one]

lemma away_ring_hom_at_b_surjective_onto_fractional_ideal (b : Fin (Y.M + 1)) {z : K} (hz : z ∈ Y.local_deriv_bound b) :
    ∃ y, away_to_function_field_ring_hom Y b y = z := by
  induction hz using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, away_ring_hom_at_b_on_generator Y b i⟩
  | algebraMap r =>
    have hr : algebraMap k (graded_direct_sum_type Y) r ∈ limit_value_degree_bound Y (0 • 1) := by
      rw [DirectSum.algebraMap_apply, zero_smul]
      exact direct_sum_of_mem_component Y 0 _
    refine ⟨Away.mk (limit_value_degree_bound Y) (xi_l_in_extended_set Y b) 0 _ hr, ?_⟩
    rw [away_to_field_hom_mk_formula, AlgHom.commutes, pow_zero, div_one]
  | add _ _ _ _ h1 h2 =>
    obtain ⟨parameter_y_at_least_one, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨parameter_y_at_least_one + y2, map_add _ _ _⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨parameter_y_at_least_one, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨parameter_y_at_least_one * y2, map_mul _ _ _⟩

def ring_equiv_away_mvPolynomial (b : Fin (Y.M + 1)) : Away (limit_value_degree_bound Y) (mv_polynomial_var_image Y b) ≃+* Y.local_deriv_bound b :=
  RingEquiv.ofBijective ((away_to_function_field_ring_hom Y b).codRestrict (Y.local_deriv_bound b) (away_ring_hom_at_b_maps_into_fractional_ideal Y b))
    ⟨fun _ _ h => away_to_field_hom_injective Y (xi_l_in_extended_set Y b) _ (congrArg Subtype.val h),
      fun z => (away_ring_hom_at_b_surjective_onto_fractional_ideal Y b z.2).imp fun _ h => Subtype.ext h⟩

@[simp] lemma away_ring_equiv_coe (b : Fin (Y.M + 1)) (y : Away (limit_value_degree_bound Y) (mv_polynomial_var_image Y b)) :
    (ring_equiv_away_mvPolynomial Y b y : K) = away_to_function_field_ring_hom Y b y := rfl

end bounded_height_framework.main_multivariable_approximation.graded_ring_localization
