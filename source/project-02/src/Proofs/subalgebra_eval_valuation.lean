import Proofs.seminorm_closure_implications
import Proofs.ring_element_basis_decomposition

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds

open coefficient_bundle curve_point_valuation_bounds affine_linear_polynomial ring_element_decomposition_kernel

variable {L : Type} [Field L] {g : ℕ}

private theorem subalgebra_closed_under_eval {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem algebra_hom_commutes_with_eval {T : Type} [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, subalgebra_closed_under_eval A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, subalgebra_closed_under_eval A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have frame_derivative_formula : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, frame_derivative_formula]
  have frame_derivative_formula : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, frame_derivative_formula]
  rfl

private theorem curve_coeff_in_ring {R : Type} [CommRing R] (C : step_function_structure_matrix_step_filtration_foundations R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem teichmuller_in_central_subalgebra {R : Type} [CommRing R] (C : step_function_structure_matrix_step_filtration_foundations R g) {a : ℕ} (b : Fin a → R) : C.snd_via_image b ∈ C.ring :=
  C.ring.add_mem (curve_coeff_in_ring C _) (C.ring.sum_mem fun _ _ => subalgebra_closed_under_smul_from_base _ _ (curve_coeff_in_ring C _))

private theorem valuation_bound_of_C_eval {R : Type} [CommRing R] {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {a : ℕ} (ha : 2 * g ≤ a)
    (b : Fin a → R) : leading_term_at_k a (C.snd_via_image b) := by
  have key : ∀ n ≤ -(a : ℤ), (∑ h, b h • C.f h).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
    have := h.2
    rw [HahnSeries.coeff_smul, power_series_basis_span.coeff_negative_degree_of_basis hC (power_series_basis_span.not_in_basis_set_beyond_twice_g hC (by omega))]
    split_ifs with h'
    · omega
    · rw [smul_zero]
  have hf := power_series_basis_span.f_k_weierstrass hC ha
  refine ⟨?_, fun n hn => ?_⟩
  · rw [step_function_structure_matrix_step_filtration_foundations.snd_via_image, HahnSeries.coeff_add, hf.1, key _ le_rfl, add_zero]
  · rw [step_function_structure_matrix_step_filtration_foundations.snd_via_image, HahnSeries.coeff_add, hf.2 n hn, key _ hn.le, add_zero]

private theorem tower_function_as_sum_of_projections (C : step_function_structure_matrix_step_filtration_foundations L g) {a : ℕ} (b : Fin a → L) :
    (⟨C.snd_via_image b, teichmuller_in_central_subalgebra C b⟩ : C.ring) = curve_gen_to_ring C a + ∑ j, b j • curve_gen_to_ring C j := by
  apply Subtype.ext
  simp only [step_function_structure_matrix_step_filtration_foundations.snd_via_image, curve_gen_to_ring, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_covering_and_lifting.smul_eq_algebraMap_mul]
  exact (Algebra.smul_def _ _).symm

private theorem relation_implies_approximation {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (h : bivariate_vanishing_with_weighted_degree_bound a b y z F) : polynomial_coefficient_vanishing_integral_covering_and_lifting a b y z F :=
  ⟨h.2, fun i j => by rw [h.1, HahnSeries.coeff_zero]⟩

private theorem condition_b_implies_condition_a (hS : main_structure_prop) (h_map_sum : coprime_interpolation_property) {C : step_function_structure_matrix_step_filtration_foundations L g} (hC : C.good_hypotheses)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : L⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z)
    (h_c_exists_3 : y ∈ C.ring) (hzC : z ∈ C.ring) {F : MvPolynomial (Fin 2) L} (hF : polynomial_coefficient_vanishing_integral_covering_and_lifting a b y z F) :
    bivariate_vanishing_with_weighted_degree_bound a b y z F := by
  obtain ⟨G, hG⟩ := (hS.relation L a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC h_c_exists_3 hzC
  rwa [(h_map_sum L a b y z ha hb hab hy hz).1.unique hF (relation_implies_approximation hG)]

private theorem valuation_of_sum_with_product {R : Type} [CommRing R] {P q r : ℕ} {w y f : R⸨X⸩}
    (hw : ∀ n < -(P : ℤ), w.coeff n = 0) (hy : leading_term_at_k q y) (hf : leading_term_at_k r f) (hP : P < q + r) :
    leading_term_at_k (q + r) (w + y * f) := by
  have hm := power_series_basis_span.weierstrass_mul hy hf
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hm.1, hw _ (by push_cast; omega), zero_add]
  · rw [HahnSeries.coeff_add, hm.2 n hn, hw _ (by omega), zero_add]

private theorem number_field_primitive_element_for_finite_set [IsAlgClosed L] (hSR : alg_hom_smoothness) {C : step_function_structure_matrix_step_filtration_foundations L g} (hC : C.good_hypotheses)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : C.ring} (hy : leading_term_at_k a y.1)
    (hz : leading_term_at_k b z.1) {F : MvPolynomial (Fin 2) L} (hF : bivariate_vanishing_with_weighted_degree_bound a b y.1 z.1 F) (χ : C.ring →ₐ[L] L)
    (h : MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0) :
    ∃ y₀ ∈ RingHom.ker χ, RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2 :=
  ⟨_, by simp [RingHom.mem_ker], (((hSR L g a b C y z F hC ha hb hab hy hz hF).2 χ).1 h).2⟩

private theorem kernel_principal_via_linear_combination {C : step_function_structure_matrix_step_filtration_foundations L g} (χ : C.ring →ₐ[L] L) {y₀ : C.ring} (hy₀ : y₀ ∈ RingHom.ker χ)
    (existence_of_differentiable_determinant_function : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) (c : ℕ → L)
    (hc : ∀ j, curve_gen_to_ring C j - algebraMap L C.ring (χ (curve_gen_to_ring C j)) - algebraMap L C.ring (c j) * y₀ ∈
      RingHom.ker χ ^ 2)
    {a : ℕ} (τ : Fin a → L) (hk : c a + ∑ j : Fin a, c j * τ j ≠ 0) :
    RingHom.ker χ ≤ Ideal.span {(curve_gen_to_ring C a + ∑ j, τ j • curve_gen_to_ring C j) -
      algebraMap L C.ring (χ (curve_gen_to_ring C a + ∑ j, τ j • curve_gen_to_ring C j))} ⊔ RingHom.ker χ ^ 2 := by
  refine kernel_generator_replacement χ hy₀ existence_of_differentiable_determinant_function hk ?_
  set e : ℕ → C.ring := fun j => curve_gen_to_ring C j - algebraMap L C.ring (χ (curve_gen_to_ring C j)) with he
  have hs : ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) =
      ∑ j : Fin a, τ j • curve_gen_to_ring C j - algebraMap L C.ring (∑ j : Fin a, τ j * χ (curve_gen_to_ring C j)) -
        algebraMap L C.ring (∑ j : Fin a, c j * τ j) * y₀ := by
    rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [he, Algebra.smul_def, map_mul]
    ring
  have frame_derivative_formula : χ (curve_gen_to_ring C a + ∑ j, τ j • curve_gen_to_ring C j) =
      χ (curve_gen_to_ring C a) + ∑ j : Fin a, τ j * χ (curve_gen_to_ring C j) := by
    simp [map_sum]
  have key : (curve_gen_to_ring C a + ∑ j, τ j • curve_gen_to_ring C j) -
      algebraMap L C.ring (χ (curve_gen_to_ring C a + ∑ j, τ j • curve_gen_to_ring C j)) -
        algebraMap L C.ring (c a + ∑ j : Fin a, c j * τ j) * y₀ =
      (e a - algebraMap L C.ring (c a) * y₀) +
        ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) := by
    rw [hs, frame_derivative_formula]
    simp only [he, map_add]
    ring
  rw [key]
  exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))

private theorem arithmetic_identities_for_genus (hg : 0 < g) :
    4 * g ^ 2 - 1 = (2 * g - 1) * (2 * g + 1) ∧ 0 < 4 * g ^ 2 - 1 ∧ 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g + 2 - 1) * (4 * g + 3) < 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) ∧
    4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g ^ 2 - 1) * (4 * g + 2) ≤ (4 * g + 2) ^ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have hM : 4 * (k + 1) ^ 2 - 1 = 4 * k ^ 2 + 8 * k + 3 := Nat.sub_eq_of_eq_add (by ring)
  rw [hM, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 4 * (k + 1) + 2 - 1 = 4 * k + 5 by omega]
  refine ⟨by ring, by omega, by nlinarith, by nlinarith, by ring, ?_⟩
  calc (4 * k ^ 2 + 8 * k + 3) * (4 * (k + 1) + 2) ≤ (4 * (k + 1) + 2) ^ 3 * (4 * (k + 1) + 2) :=
        Nat.mul_le_mul_right _ (by nlinarith)
    _ = (4 * (k + 1) + 2) ^ 4 := by ring

theorem compound_implication_five_holds : compound_implication_five := by
  intro intro_var_4 h_map_sum L _ _ g C t hg h_j_bound_5 ht hC
  classical
  have hS := intro_var_4.height_with_iff
  have hSR := intro_var_4.root_valuation_transfer_holds
  obtain ⟨h1, h2, h3⟩ := (intro_var_4.ideal_integral_closure_2 g).1 L C hC
  obtain ⟨scaled_torsion_identity, omega1_relation, hK, hlt, hsum, hMN⟩ := arithmetic_identities_for_genus hg
  set M := 4 * g ^ 2 - 1 with matrix_def_proof
  set K := 12 * M + 1 with h_k_def_2
  set N := (4 * g + 2) ^ 4 with card_def_2
  have kernel_nonzero : ∀ k : ℕ, 0 < k → k ≤ N → (k : L) ≠ 0 := by
    intro k hk transition_bound h0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk transition_bound
    apply h_j_bound_5
    rw [small, hc, Nat.cast_mul, h0, zero_mul]
  have h_intro_26 : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      apply kernel_nonzero (j - i) (by omega) (by omega)
      rw [Nat.cast_sub hij.le, heq, sub_self]
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have four_n_le_bound : 4 * g + 2 ≤ N := Nat.le_self_pow (by norm_num) _
  have m_bound_2 : M ≤ N := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hMN
  have hu2 : IsUnit ((4 * g + 2 : ℕ) : L) := (kernel_nonzero _ (by omega) four_n_le_bound).isUnit
  have h_coprime : (2 * g).Coprime (2 * g + 1) := by simp
  have coprime_squares : (4 * g + 2).Coprime (4 * g + 3) := by
    rw [show 4 * g + 3 = 4 * g + 2 + 1 by ring]
    simp
  have coprime_13m_plus_one : M.Coprime (13 * M + 1) := by simp
  have h_r_bound_le_qy : leading_term_at_k (2 * g) (C.f (2 * g)) := power_series_basis_span.f_k_weierstrass hC le_rfl
  have jac_det_field : leading_term_at_k (2 * g + 1) (C.f (2 * g + 1)) := power_series_basis_span.f_k_weierstrass hC (by omega)
  have hfK : leading_term_at_k K (C.f K) := power_series_basis_span.f_k_weierstrass hC hK
  have monomial_degree_lt : ∀ F₁, polynomial_coefficient_vanishing_integral_covering_and_lifting (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ →
      leading_term_at_k M (t • MvPolynomial.aeval ![C.f (2 * g), C.f (2 * g + 1)] (MvPolynomial.pderiv 1 F₁)) := by
    intro F₁ hF₁
    rw [scaled_torsion_identity]
    exact ((h_map_sum L _ _ _ _ (by omega) (by omega) h_coprime h_r_bound_le_qy jac_det_field).2 F₁ hF₁).2.1 t ht
  have h_convolution_2 : ∀ (b : Fin (4 * g + 2) → L) (b' : Fin (4 * g + 3) → L) (F₂ : MvPolynomial (Fin 2) L)
      (y : L⸨X⸩), bivariate_vanishing_with_weighted_degree_bound (4 * g + 2) (4 * g + 3) (C.snd_via_image b) (C.snd_via_image b') F₂ → leading_term_at_k M y →
      leading_term_at_k (13 * M + 1) (MvPolynomial.aeval ![C.snd_via_image b, C.snd_via_image b'] (MvPolynomial.pderiv 1 F₂) + y * C.f K) := by
    intro b b' F₂ y hF₂ hy
    have hm := derivative_valuation_bound_curve_point_valuation_bounds (by omega) hu2 (valuation_bound_of_C_eval hC (by omega) b)
      (valuation_bound_of_C_eval hC (by omega) b') hF₂
    rw [← hsum]
    refine valuation_of_sum_with_product (fun n hn => ?_) hy hfK hlt
    have h0 := hm.2 n hn
    rw [HahnSeries.coeff_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Units.ne_zero _)
  constructor
  swap
  · rintro ⟨b, b', d, -, -, ⟨F₁, F₂, F₃, y, hF₁, hF₂, hy, h_iterated_bounds, h_g_bound_4⟩, hd⟩
    have h_bound_plus_kappa := valuation_bound_of_C_eval hC (by omega : 2 * g ≤ 4 * g + 2) fun h => ((b h : ℕ) : L)
    have hZ2 := valuation_bound_of_C_eval hC (by omega : 2 * g ≤ 4 * g + 3) fun h => ((b' h : ℕ) : L)
    have hR₁ := condition_b_implies_condition_a hS h_map_sum hC (by omega) (by omega) h_coprime h_r_bound_le_qy jac_det_field (curve_coeff_in_ring C _) (curve_coeff_in_ring C _) hF₁
    have hR₂ := condition_b_implies_condition_a hS h_map_sum hC (by omega) (by omega) coprime_squares h_bound_plus_kappa hZ2 (teichmuller_in_central_subalgebra C _)
      (teichmuller_in_central_subalgebra C _) hF₂
    have hP1 := subalgebra_closed_under_eval C.ring (curve_coeff_in_ring C (2 * g)) (curve_coeff_in_ring C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    have hW := subalgebra_closed_under_eval C.ring (teichmuller_in_central_subalgebra C fun h => ((b h : ℕ) : L)) (teichmuller_in_central_subalgebra C fun h => ((b' h : ℕ) : L))
      (MvPolynomial.pderiv 1 F₂)
    have h_c_exists_3 : y ∈ C.ring := hy ▸ subalgebra_closed_under_smul_from_base _ t hP1
    have integrality_result : leading_term_at_k M y := hy ▸ monomial_degree_lt F₁ hF₁
    have obtain_decomp := h_convolution_2 _ _ F₂ y hR₂ integrality_result
    have hzC := C.ring.add_mem hW (C.ring.mul_mem h_c_exists_3 (curve_coeff_in_ring C K))
    have h_remaining_28 := condition_b_implies_condition_a hS h_map_sum hC omega1_relation (by omega) coprime_13m_plus_one integrality_result obtain_decomp h_c_exists_3 hzC h_iterated_bounds
    have h_sr_result := hSR L g M (13 * M + 1) C ⟨y, h_c_exists_3⟩ ⟨_, hzC⟩ F₃ hC omega1_relation (by omega) coprime_13m_plus_one integrality_result obtain_decomp h_remaining_28
    refine h1.2 fun χ => ?_
    by_cases h_chi_zero : χ ⟨y, h_c_exists_3⟩ = 0
    · refine number_field_primitive_element_for_finite_set hSR hC (by omega) (by omega) coprime_squares (y := ⟨_, teichmuller_in_central_subalgebra C _⟩)
        (z := ⟨_, teichmuller_in_central_subalgebra C _⟩) h_bound_plus_kappa hZ2 hR₂ χ ?_
      rw [← algebra_hom_commutes_with_eval C.ring χ (teichmuller_in_central_subalgebra C _) (teichmuller_in_central_subalgebra C _)]
      intro h0
      apply hd
      rw [h_g_bound_4]
      refine h_sr_result.1.2 ⟨χ, h_chi_zero, ?_⟩
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + ⟨y, h_c_exists_3⟩ * ⟨C.f K, curve_coeff_in_ring C K⟩ := rfl
      rw [this, map_add, map_mul, h0, h_chi_zero, zero_mul, add_zero]
    · refine number_field_primitive_element_for_finite_set hSR hC (by omega) (by omega) h_coprime (y := ⟨_, curve_coeff_in_ring C _⟩)
        (z := ⟨_, curve_coeff_in_ring C _⟩) h_r_bound_le_qy jac_det_field hR₁ χ ?_
      rw [← algebra_hom_commutes_with_eval C.ring χ (curve_coeff_in_ring C _) (curve_coeff_in_ring C _)]
      intro h0
      apply h_chi_zero
      have : (⟨y, h_c_exists_3⟩ : C.ring) = algebraMap L C.ring t * ⟨_, hP1⟩ :=
        Subtype.ext (by
          change y = ((algebraMap L C.ring t * ⟨_, hP1⟩ : C.ring) : L⸨X⸩)
          rw [hy, integral_covering_and_lifting.smul_eq_algebraMap_mul]
          rfl)
      rw [this, map_mul, AlgHom.commutes, h0, mul_zero]
  · intro destructured_hyp
    obtain ⟨F₁, hR₁⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) h_coprime h_r_bound_le_qy jac_det_field).2.2.2 g C inferInstance hC
      (curve_coeff_in_ring C _) (curve_coeff_in_ring C _)
    have hP1 := subalgebra_closed_under_eval C.ring (curve_coeff_in_ring C (2 * g)) (curve_coeff_in_ring C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    set yr : C.ring := ⟨_, subalgebra_closed_under_smul_from_base _ t hP1⟩ with hyr
    have integrality_result : leading_term_at_k M yr.1 := monomial_degree_lt F₁ (relation_implies_approximation hR₁)
    obtain ⟨hy1, hy2⟩ := valuation_exact_order integrality_result
    have hQ := h3 M yr (fun h => hy1 (congrArg Subtype.val h)) hy2
    have h_finite_chars : {χ : C.ring →ₐ[L] L | χ yr = 0}.Finite := Set.finite_of_encard_le_coe hQ
    set Z := h_finite_chars.toFinset with z_def_3
    have hZc : Z.card ≤ M := by
      rw [h_finite_chars.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    choose y₀ hy₀ existence_of_differentiable_determinant_function using h1.1 destructured_hyp
    have he : ∀ (χ : C.ring →ₐ[L] L) j,
        curve_gen_to_ring C j - algebraMap L C.ring (χ (curve_gen_to_ring C j)) ∈ RingHom.ker χ := fun χ j => by
      simp [RingHom.mem_ker]
    choose c hc using fun χ j => kernel_element_modulus_principal χ (hy₀ χ) (existence_of_differentiable_determinant_function χ) (he χ j)
    have hc0 : ∀ χ, ∃ j ≤ 4 * g + 1, c χ j ≠ 0 := by
      intro χ
      by_contra! cubic_diophantine_bound_for_helper_fn
      apply h2 χ
      refine (kernel_le_span_of_differences hC χ).trans ?_
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have := hc χ j
      rw [cubic_diophantine_bound_for_helper_fn j (by omega), map_zero, zero_mul, sub_zero] at this
      exact this
    obtain ⟨τ, hτ⟩ := schwartz_lemma_style_avoidance h_intro_26 Z (hZc.trans m_bound_2) (fun χ => c χ (4 * g + 2))
      (fun χ (j : Fin (4 * g + 2)) => c χ j) (fun χ _ => Or.inr fun frame_derivative_formula => by
        obtain ⟨j, hj, hcj⟩ := hc0 χ
        exact hcj (congrFun frame_derivative_formula ⟨j, by omega⟩))
    set bL : Fin (4 * g + 2) → L := fun h => ((τ h : ℕ) : L) with hbL
    set teichmuller_lift : C.ring := ⟨C.snd_via_image bL, teichmuller_in_central_subalgebra C bL⟩ with h_lift_def
    have tower_as_proj_sum : teichmuller_lift = curve_gen_to_ring C (4 * g + 2) + ∑ j, bL j • curve_gen_to_ring C j := tower_function_as_sum_of_projections C bL
    have hgen : ∀ χ ∈ Z, RingHom.ker χ ≤ Ideal.span {teichmuller_lift - algebraMap L C.ring (χ teichmuller_lift)} ⊔ RingHom.ker χ ^ 2 := by
      intro χ hχ
      rw [tower_as_proj_sum]
      exact kernel_principal_via_linear_combination χ (hy₀ χ) (existence_of_differentiable_determinant_function χ) (c χ) (hc χ) bL (hτ χ hχ)
    have h_val_bound_14 : leading_term_at_k (4 * g + 2) teichmuller_lift.1 := valuation_bound_of_C_eval hC (by omega) bL
    have last_component_3 : ∀ χ : C.ring →ₐ[L] L, ∃ T : Finset (C.ring →ₐ[L] L), T.card ≤ 4 * g + 2 ∧
        ∀ χ' : C.ring →ₐ[L] L, χ' teichmuller_lift = χ teichmuller_lift → χ' ∈ T := by
      intro χ
      obtain ⟨hw1, exists_lift_with_decomposition⟩ := valuation_exact_order (valuation_shift_invariance_ring_element_decomposition_kernel (by omega) h_val_bound_14 (χ teichmuller_lift))
      have hQ' := h3 (4 * g + 2) (teichmuller_lift - algebraMap L C.ring (χ teichmuller_lift)) (fun h => hw1 (congrArg Subtype.val h)) exists_lift_with_decomposition
      have hfin := Set.finite_of_encard_le_coe hQ'
      refine ⟨hfin.toFinset, ?_, fun χ' h => ?_⟩
      · rw [hfin.encard_eq_coe_toFinset_card] at hQ'
        exact_mod_cast hQ'
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_sub, AlgHom.commutes, h]
        simp
    choose T h_continuous_4 hT using last_component_3
    set P := Z.biUnion fun χ => ((T χ).erase χ).image fun χ' => (χ, χ') with h_p_def_4
    have hPc : P.card ≤ N := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun χ _ => Finset.card_image_le.trans
        (Finset.card_erase_le.trans (h_continuous_4 χ))).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hZc).trans hMN
    obtain ⟨τ', hτ'⟩ := schwartz_lemma_style_avoidance h_intro_26 P hPc
      (fun p => p.2 (curve_gen_to_ring C (4 * g + 3)) - p.1 (curve_gen_to_ring C (4 * g + 3)))
      (fun p (j : Fin (4 * g + 3)) => p.2 (curve_gen_to_ring C j) - p.1 (curve_gen_to_ring C j)) (fun p hp => Or.inr fun frame_derivative_formula => by
        obtain ⟨χ, -, hp'⟩ := Finset.mem_biUnion.1 hp
        obtain ⟨χ', hχ', rfl⟩ := Finset.mem_image.1 hp'
        apply (Finset.mem_erase.1 hχ').1
        apply character_uniqueness_on_basis hC
        intro j hj
        have := congrFun frame_derivative_formula ⟨j, by omega⟩
        simpa [sub_eq_zero] using this)
    set tau_embedding : Fin (4 * g + 3) → L := fun h => ((τ' h : ℕ) : L) with h_tau_def
    set teichmuller_ring_elem : C.ring := ⟨C.snd_via_image tau_embedding, teichmuller_in_central_subalgebra C tau_embedding⟩ with lift_sequence_def
    have unit_series_finite_support : leading_term_at_k (4 * g + 3) teichmuller_ring_elem.1 := valuation_bound_of_C_eval hC (by omega) tau_embedding
    have h_alg_hom : ∀ ψ : C.ring →ₐ[L] L,
        ψ teichmuller_ring_elem = ψ (curve_gen_to_ring C (4 * g + 3)) + ∑ j : Fin (4 * g + 3), ψ (curve_gen_to_ring C j) * tau_embedding j := by
      intro ψ
      have h_sum_eq_7 : teichmuller_ring_elem = curve_gen_to_ring C (4 * g + 3) + ∑ j, tau_embedding j • curve_gen_to_ring C j := tower_function_as_sum_of_projections C tau_embedding
      rw [h_sum_eq_7, map_add, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hsep : ∀ χ ∈ Z, ∀ χ' : C.ring →ₐ[L] L, χ' teichmuller_lift = χ teichmuller_lift → χ' teichmuller_ring_elem = χ teichmuller_ring_elem → χ' = χ := by
      intro χ hχ χ' hy' hz'
      by_contra hne'
      have hp : (χ, χ') ∈ P := Finset.mem_biUnion.2
        ⟨χ, hχ, Finset.mem_image.2 ⟨χ', Finset.mem_erase.2 ⟨hne', hT χ χ' hy'⟩, rfl⟩⟩
      apply hτ' _ hp
      rw [h_alg_hom, h_alg_hom] at hz'
      have hs : ∑ j : Fin (4 * g + 3), (χ' (curve_gen_to_ring C j) - χ (curve_gen_to_ring C j)) * tau_embedding j =
          ∑ j : Fin (4 * g + 3), χ' (curve_gen_to_ring C j) * tau_embedding j - ∑ j : Fin (4 * g + 3), χ (curve_gen_to_ring C j) * tau_embedding j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
      rw [hs]
      linear_combination hz'
    obtain ⟨F₂, hR₂⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) coprime_squares h_val_bound_14 unit_series_finite_support).2.2.2 g C inferInstance hC
      teichmuller_lift.2 teichmuller_ring_elem.2
    have hW := subalgebra_closed_under_eval C.ring teichmuller_lift.2 teichmuller_ring_elem.2 (MvPolynomial.pderiv 1 F₂)
    have obtain_decomp := h_convolution_2 bL tau_embedding F₂ yr.1 hR₂ integrality_result
    have hzC := C.ring.add_mem hW (C.ring.mul_mem yr.2 (curve_coeff_in_ring C K))
    obtain ⟨F₃, h_remaining_28⟩ := (hS.relation L _ _ _ _ omega1_relation (by omega) coprime_13m_plus_one integrality_result obtain_decomp).2.2.2 g C inferInstance hC yr.2 hzC
    have h_sr_result := hSR L g M (13 * M + 1) C yr ⟨_, hzC⟩ F₃ hC omega1_relation (by omega) coprime_13m_plus_one integrality_result obtain_decomp h_remaining_28
    refine ⟨fun h => (τ h : ℕ), fun h => (τ' h : ℕ), F₃.coeff 0, fun h => (τ h).is_le, fun h => (τ' h).is_le,
      ⟨F₁, F₂, F₃, yr.1, relation_implies_approximation hR₁, relation_implies_approximation hR₂, rfl,
        relation_implies_approximation h_remaining_28, rfl⟩, ?_⟩
    intro h0
    obtain ⟨χ, h_chi_zero, h_chi_apply⟩ := h_sr_result.1.1 h0
    have h_chi_in_z : χ ∈ Z := by
      rw [z_def_3, Set.Finite.mem_toFinset]
      exact h_chi_zero
    have h_chi_eq_zero : χ ⟨_, hW⟩ = 0 := by
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + yr * ⟨C.f K, curve_coeff_in_ring C K⟩ := rfl
      rw [this, map_add, map_mul, h_chi_zero, zero_mul, add_zero] at h_chi_apply
      exact h_chi_apply
    have homogeneous_form_eval_diophantine_approximation_main_2 : χ ⟨_, hW⟩ = MvPolynomial.eval ![χ teichmuller_lift, χ teichmuller_ring_elem] (MvPolynomial.pderiv 1 F₂) :=
      algebra_hom_commutes_with_eval C.ring χ teichmuller_lift.2 teichmuller_ring_elem.2 _
    rw [homogeneous_form_eval_diophantine_approximation_main_2] at h_chi_eq_zero
    exact ((hSR L g _ _ C teichmuller_lift teichmuller_ring_elem F₂ hC (by omega) (by omega) coprime_squares h_val_bound_14 unit_series_finite_support hR₂).2 χ).2
      ⟨hsep χ h_chi_in_z, hgen χ h_chi_in_z⟩ h_chi_eq_zero

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
