import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace main_result_cone_prop_implication

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

section Poly

variable {L A σ : Type} [Field L] [Field A] [Algebra L A]

theorem aeval_smul_monomial (c : A) (x : σ → A) (d : σ →₀ ℕ) (a : L) :
    aeval (c • x) (monomial d a) = c ^ d.degree * aeval x (monomial d a) := by
  simp only [aeval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul]
  have h : (d.prod fun _ k => c ^ k) = c ^ d.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [h]; ring

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {G : MvPolynomial σ L} {e : ℕ} (hG : G.IsHomogeneous e)
    (c : A) (x : σ → A) : aeval (c • x) G = c ^ e * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_smul_monomial, Finsupp.degree_apply, ← hG.degree_eq_sum_deg_support hd]

def hom (b : σ) (e : ℕ) (P : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ d ∈ P.support, monomial (d + Finsupp.single b (e - d.degree)) (P.coeff d)

theorem eta_l_combined_bound {P : MvPolynomial σ L} {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    d.degree ≤ P.totalDegree := le_totalDegree hd

theorem dehomogenized_is_homogeneous (b : σ) {e : ℕ} {P : MvPolynomial σ L} (h : P.totalDegree ≤ e) :
    (hom b e P).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ (by
    rw [map_add, Finsupp.degree_single]
    have := eta_l_combined_bound hd
    omega)

theorem hom_aeval_eq_aeval (b : σ) {e : ℕ} {P : MvPolynomial σ L} (h : P.totalDegree ≤ e) (x : σ → A)
    (hb : x b ≠ 0) : aeval x (hom b e P) = x b ^ e * aeval ((x b)⁻¹ • x) P := by
  conv_rhs => rw [P.as_sum]
  simp only [hom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_smul_monomial]
  obtain ⟨k, hk⟩ : ∃ k, e = d.degree + k := ⟨e - d.degree, by have := eta_l_combined_bound hd; omega⟩
  subst hk
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

end Poly

section reduction_problem_data

variable {L K : Type} [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1))
  (u : Fin (X.M + 1) → L)

def local_approximation_and_group_action : Prop := ∀ P Q : MvPolynomial (Fin (X.M + 1)) L,
  aeval (fun a => X.x a / X.x b) P = aeval (fun a => X.x a / X.x b) Q → aeval u P = aeval u Q

theorem mem_local_ring_iff_aeval {a : K} :
    a ∈ X.local_deriv_bound b ↔ ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a := by
  rw [auxiliary_polynomial_system_height_bound_transcendence.local_deriv_bound, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]

def localization_eval_map_localization_and_homogeneous_decomposition (a : K) : L := by
  classical
  exact if h : ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a then
    aeval u h.choose else 0

variable {X b u}

theorem localization_eval_well_defined_localization_and_homogeneous_decomposition (h_wd_eq : local_approximation_and_group_action X b u) {P : MvPolynomial (Fin (X.M + 1)) L} {a : K}
    (hP : aeval (fun i => X.x i / X.x b) P = a) : localization_eval_map_localization_and_homogeneous_decomposition X b u a = aeval u P := by
  have h : ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a := ⟨P, hP⟩
  rw [localization_eval_map_localization_and_homogeneous_decomposition, dite_eq_left_of_eq_true (eq_true h)]
  exact h_wd_eq _ _ (h.choose_spec.trans hP.symm)

variable (X b u) in
def jac_times_prod (h_wd_eq : local_approximation_and_group_action X b u) : X.local_deriv_bound b →ₐ[L] L where
  toFun s := localization_eval_map_localization_and_homogeneous_decomposition X b u s
  map_one' := by simpa using localization_eval_well_defined_localization_and_homogeneous_decomposition h_wd_eq (P := 1) (a := 1) (by simp)
  map_mul' s t := by
    obtain ⟨P, hP⟩ := (mem_local_ring_iff_aeval X b).1 s.2
    obtain ⟨Q, hQ⟩ := (mem_local_ring_iff_aeval X b).1 t.2
    rw [Subalgebra.coe_mul, localization_eval_well_defined_localization_and_homogeneous_decomposition h_wd_eq (P := P * Q) (by rw [map_mul, hP, hQ]), localization_eval_well_defined_localization_and_homogeneous_decomposition h_wd_eq hP,
      localization_eval_well_defined_localization_and_homogeneous_decomposition h_wd_eq hQ, map_mul]
  map_zero' := by simpa using localization_eval_well_defined_localization_and_homogeneous_decomposition h_wd_eq (P := 0) (a := 0) (by simp)
  map_add' s t := by
    obtain ⟨P, hP⟩ := (mem_local_ring_iff_aeval X b).1 s.2
    obtain ⟨Q, hQ⟩ := (mem_local_ring_iff_aeval X b).1 t.2
    rw [Subalgebra.coe_add, localization_eval_well_defined_localization_and_homogeneous_decomposition h_wd_eq (P := P + Q) (by rw [map_add, hP, hQ]), localization_eval_well_defined_localization_and_homogeneous_decomposition h_wd_eq hP,
      localization_eval_well_defined_localization_and_homogeneous_decomposition h_wd_eq hQ, map_add]
  commutes' c := by
    rw [Subalgebra.coe_algebraMap, localization_eval_well_defined_localization_and_homogeneous_decomposition h_wd_eq (P := C c) (by rw [aeval_C])]
    simp

variable (X b u) in
def valuation_maximal_ideal (h_wd_eq : local_approximation_and_group_action X b u) : PrimeSpectrum (X.local_deriv_bound b) :=
  ⟨RingHom.ker (jac_times_prod X b u h_wd_eq), RingHom.ker_isPrime _⟩

theorem localization_point_is_maximal (h_wd_eq : local_approximation_and_group_action X b u) : (valuation_maximal_ideal X b u h_wd_eq).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (jac_times_prod X b u h_wd_eq) fun c =>
    ⟨algebraMap L _ c, (jac_times_prod X b u h_wd_eq).commutes c⟩

theorem stalk_image_membership_iff (h_wd_eq : local_approximation_and_group_action X b u) {r : K} : r ∈ X.stalk_image_subring b (valuation_maximal_ideal X b u h_wd_eq) ↔
    ∃ P S : MvPolynomial (Fin (X.M + 1)) L, aeval u S ≠ 0 ∧
      aeval (fun i => X.x i / X.x b) S * r = aeval (fun i => X.x i / X.x b) P := by
  constructor
  · rintro ⟨s, hs, hsr⟩
    obtain ⟨S, hS⟩ := (mem_local_ring_iff_aeval X b).1 s.2
    obtain ⟨P, hP⟩ := (mem_local_ring_iff_aeval X b).1 hsr
    refine ⟨P, S, fun h0 => hs ?_, by rw [hS, hP]⟩
    change localization_eval_map_localization_and_homogeneous_decomposition X b u s = 0
    rw [localization_eval_well_defined_localization_and_homogeneous_decomposition h_wd_eq hS, h0]
  · rintro ⟨P, S, hS, h⟩
    refine ⟨⟨_, (mem_local_ring_iff_aeval X b).2 ⟨S, rfl⟩⟩, fun h0 => hS ?_, ?_⟩
    · have h1 : localization_eval_map_localization_and_homogeneous_decomposition X b u (aeval (fun i => X.x i / X.x b) S) = 0 := h0
      rwa [localization_eval_well_defined_localization_and_homogeneous_decomposition h_wd_eq rfl] at h1
    · change aeval (fun i => X.x i / X.x b) S * r ∈ X.local_deriv_bound b
      exact h ▸ (mem_local_ring_iff_aeval X b).2 ⟨P, rfl⟩

variable (X b u) in
def fraction_representative (r : K) : L := by
  classical
  exact if h : ∃ integer_matrix_properties : MvPolynomial (Fin (X.M + 1)) L × MvPolynomial (Fin (X.M + 1)) L,
      aeval u integer_matrix_properties.2 ≠ 0 ∧
        aeval (fun i => X.x i / X.x b) integer_matrix_properties.2 * r = aeval (fun i => X.x i / X.x b) integer_matrix_properties.1
    then aeval u h.choose.1 / aeval u h.choose.2 else 0

theorem fraction_representative_well_defined (h_wd_eq : local_approximation_and_group_action X b u) {r : K} {P S : MvPolynomial (Fin (X.M + 1)) L}
    (hS : aeval u S ≠ 0)
    (h : aeval (fun i => X.x i / X.x b) S * r = aeval (fun i => X.x i / X.x b) P) :
    fraction_representative X b u r = aeval u P / aeval u S := by
  have h' : ∃ integer_matrix_properties : MvPolynomial (Fin (X.M + 1)) L × MvPolynomial (Fin (X.M + 1)) L,
      aeval u integer_matrix_properties.2 ≠ 0 ∧
        aeval (fun i => X.x i / X.x b) integer_matrix_properties.2 * r = aeval (fun i => X.x i / X.x b) integer_matrix_properties.1 :=
    ⟨(P, S), hS, h⟩
  rw [fraction_representative, dite_eq_left_of_eq_true (eq_true h')]
  obtain ⟨hS', h2⟩ := h'.choose_spec
  have key := h_wd_eq (h'.choose.2 * P) (S * h'.choose.1) (by
    simp only [map_mul]; rw [← h, ← h2]; ring)
  simp only [map_mul] at key
  rw [div_eq_div_iff hS' hS]
  linear_combination -key

variable (X b u) in
def ev (h_wd_eq : local_approximation_and_group_action X b u) : center_subring (valuation_maximal_ideal X b u h_wd_eq) →ₐ[L] L where
  toFun r := fraction_representative X b u r
  map_one' := by
    rw [OneMemClass.coe_one, fraction_representative_well_defined h_wd_eq (P := 1) (S := 1) (by simp) (by simp)]
    simp
  map_mul' r t := by
    obtain ⟨P, S, hS, h⟩ := (stalk_image_membership_iff h_wd_eq).1 r.2
    obtain ⟨Q, T, hT, h'⟩ := (stalk_image_membership_iff h_wd_eq).1 t.2
    rw [MulMemClass.coe_mul, fraction_representative_well_defined h_wd_eq hS h, fraction_representative_well_defined h_wd_eq hT h',
      fraction_representative_well_defined h_wd_eq (P := P * Q) (S := S * T) (by rw [map_mul]; exact mul_ne_zero hS hT)
        (by simp only [map_mul]
            linear_combination (aeval (fun i => X.x i / X.x b) T * (t : K)) * h +
          aeval (fun i => X.x i / X.x b) P * h')]
    rw [map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [ZeroMemClass.coe_zero, fraction_representative_well_defined h_wd_eq (P := 0) (S := 1) (by simp) (by simp)]
    simp
  map_add' r t := by
    obtain ⟨P, S, hS, h⟩ := (stalk_image_membership_iff h_wd_eq).1 r.2
    obtain ⟨Q, T, hT, h'⟩ := (stalk_image_membership_iff h_wd_eq).1 t.2
    rw [AddMemClass.coe_add, fraction_representative_well_defined h_wd_eq hS h, fraction_representative_well_defined h_wd_eq hT h',
      fraction_representative_well_defined h_wd_eq (P := T * P + S * Q) (S := S * T) (by rw [map_mul]; exact mul_ne_zero hS hT)
        (by simp only [map_mul, map_add]; linear_combination aeval (fun i => X.x i / X.x b) T * h +
          aeval (fun i => X.x i / X.x b) S * h')]
    simp only [map_mul, map_add]
    field_simp
  commutes' c := by
    change fraction_representative X b u (algebraMap L K c) = c
    rw [fraction_representative_well_defined h_wd_eq (P := C c) (S := 1) (by simp) (by simp)]
    simp

end reduction_problem_data

theorem h_vanishes_on_U : cone_lift_preserves_embedding := by
  intro cp L K _ _ _ X y b hy hb
  have h_wd_eq : local_approximation_and_group_action X b (fun a => y a / y b) := fun P Q h =>
    sub_eq_zero.1 (by simpa [map_sub] using cp L K X y b (P - Q) hy hb (by simp [map_sub, h]))
  have hx : (fun a => X.x a / X.x b) = (X.x b)⁻¹ • X.x := by
    funext a; simp [div_eq_inv_mul]
  have h_eval_pair : (fun a => y a / y b) = (y b)⁻¹ • y := by
    funext a; simp [div_eq_inv_mul]
  have hxb := X.x_ne b
  refine ⟨valuation_maximal_ideal X b _ h_wd_eq, ev X b _ h_wd_eq, localization_point_is_maximal h_wd_eq, fun r v => ⟨?_, ?_⟩⟩
  · rintro ⟨G, H, e, hG, hH, h_elimination_bound, hr, frame_derivative_formula⟩
    have h_aeval_ne_zero_10 : aeval (fun a => y a / y b) H ≠ 0 := by
      rw [h_eval_pair, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hH]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) h_elimination_bound
    have h_remaining_21 : aeval X.x H ≠ 0 := by
      intro h0
      apply h_aeval_ne_zero_10
      have := h_wd_eq H 0 (by rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hH, h0, mul_zero, map_zero])
      simpa using this
    have hrel : aeval (fun a => X.x a / X.x b) H * r = aeval (fun a => X.x a / X.x b) G := by
      rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hH, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hG, hr]
      field_simp
    refine ⟨(stalk_image_membership_iff h_wd_eq).2 ⟨G, H, h_aeval_ne_zero_10, hrel⟩, ?_⟩
    change fraction_representative X b _ r = v
    rw [fraction_representative_well_defined h_wd_eq h_aeval_ne_zero_10 hrel, frame_derivative_formula, h_eval_pair, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hH,
      aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hG]
    have : (y b)⁻¹ ^ e ≠ 0 := pow_ne_zero _ (inv_ne_zero hb)
    field_simp
  · rintro ⟨h, homogeneous_form_eval_diophantine_approximation_main_2⟩
    obtain ⟨P, S, hS, hrel⟩ := (stalk_image_membership_iff h_wd_eq).1 h
    have eval_diophantine_fn : fraction_representative X b _ r = v := homogeneous_form_eval_diophantine_approximation_main_2
    rw [fraction_representative_well_defined h_wd_eq hS hrel] at eval_diophantine_fn
    set e := max P.totalDegree S.totalDegree
    have hPe : P.totalDegree ≤ e := le_max_left _ _
    have h_house_bound_10 : S.totalDegree ≤ e := le_max_right _ _
    have filtered_set_2 : aeval (fun a => X.x a / X.x b) S ≠ 0 := by
      intro h0
      apply hS
      have := h_wd_eq S 0 (by rw [h0, map_zero])
      simpa using this
    refine ⟨hom b e P, hom b e S, e, dehomogenized_is_homogeneous b hPe, dehomogenized_is_homogeneous b h_house_bound_10, ?_, ?_, ?_⟩
    · rw [hom_aeval_eq_aeval b h_house_bound_10 y hb, ← h_eval_pair]
      exact mul_ne_zero (pow_ne_zero _ hb) hS
    · rw [hom_aeval_eq_aeval b hPe X.x hxb, hom_aeval_eq_aeval b h_house_bound_10 X.x hxb, ← hx, ← hrel]
      field_simp
    · rw [hom_aeval_eq_aeval b hPe y hb, hom_aeval_eq_aeval b h_house_bound_10 y hb, ← h_eval_pair, ← eval_diophantine_fn]
      field_simp

end main_result_cone_prop_implication

theorem main_result_cone_prop_implication : cone_lift_preserves_embedding :=
  main_result_cone_prop_implication.h_vanishes_on_U

end bounded_height_framework.schanuel_main
