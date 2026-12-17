module
public import Proofs.weighted_homogeneous_reduction_2
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial descent_data_frobenius_lifting

theorem cone_approx_exists_iff (𝒞 : Cone) (g e b : ℕ) :
    𝒞.cone_weighted_homogeneous_root_condition g e b ↔ ∃ p₁, 𝒞.cone_weighted_homogeneous_root_separable g e b p₁ :=
  ⟨fun ⟨root, q, p₁, h⟩ => ⟨p₁, root, q, h⟩, fun ⟨p₁, root, q, h⟩ => ⟨root, q, p₁, h⟩⟩

theorem cone_approx_monotone_in_p {𝒞 : Cone} {g e b p₁ p₂ : ℕ} (hp : p₁ ≤ p₂)
    (h : 𝒞.cone_weighted_homogeneous_root_separable g e b p₁) : 𝒞.cone_weighted_homogeneous_root_separable g e b p₂ := by
  obtain ⟨root, q, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨root, q, h₁, h₂, h₃, fun p _ hp' => h₄ p (hp.trans_lt hp')⟩

theorem cone_approx_seq_monotone {𝒞 : Cone} {g e b : ℕ} {p₁ p₂ : ℕ → ℕ} (hp : ∀ d, p₁ d ≤ p₂ d)
    (h : 𝒞.cone_witt_vector_condition g e b p₁) : 𝒞.cone_witt_vector_condition g e b p₂ :=
  fun d p _ hp' => h d p ((hp d).trans_lt hp')

theorem cone_property_monotone_in_c {𝒞 : Cone} {c c' : ℕ} (hc : c ≤ c') (h : 𝒞.cone_bounded_degree_monic_family c) :
    𝒞.cone_bounded_degree_monic_family c' := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, hq, hsum.trans hc⟩

theorem cone_property_exists (𝒞 : Cone) : ∃ c, 𝒞.cone_bounded_degree_monic_family c := by
  choose q hq using 𝒞.integral
  exact ⟨_, q, fun y _ => hq y, le_rfl⟩

theorem cone_property_from_square {𝒞 : Cone} {s : ℕ} (h : 𝒞.bounded_size_condition s) :
    𝒞.cone_bounded_degree_monic_family (s * s) := by
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := h
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.1⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem bound_monotone_in_all_params {p₁ p₂ b b' c c' : ℕ} (hp : p₁ ≤ p₂) (hb : b ≤ b') (hc : c ≤ c') :
    max_p1_b_plus_c p₁ b c ≤ max_p1_b_plus_c p₂ b' c' :=
  max_le_max hp (add_le_add hb hc)

theorem triple_fn_a_is_primitive_recursive : Primrec fun x : ℕ × ℕ × ℕ => max_p1_b_plus_c x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem triple_fn_a_is_computable : Computable fun x : ℕ × ℕ × ℕ => max_p1_b_plus_c x.1 x.2.1 x.2.2 :=
  triple_fn_a_is_primitive_recursive.to_comp

theorem triple_fn_b_is_primitive_recursive :
    Primrec fun x : ℕ × ℕ × ℕ => max_p1_b_plus_s_squared x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem triple_fn_b_is_computable :
    Computable fun x : ℕ × ℕ × ℕ => max_p1_b_plus_s_squared x.1 x.2.1 x.2.2 :=
  triple_fn_b_is_primitive_recursive.to_comp

theorem g_strictly_less_than_g_times_f_minus_two {g : ℕ} (hg : 0 < g) : g < g * dimension_formula_g g - 2 := by
  have h : 5 ≤ dimension_formula_g g := by
    unfold dimension_formula_g
    omega
  have := Nat.mul_le_mul_left g h
  omega

theorem polynomial_degree_reduction (h_main_bound_3 : degree_bound_reduction) (hoff : weighted_homogeneous_nonvanishing_graded_kernel_cone)
    (h_module_closure : degree_increment) {𝒞 : Cone} {c : ℕ} (hc : 𝒞.cone_bounded_degree_monic_family c) {p : ℕ}
    [Fact p.Prime] {k D : Type} [Field k] [Infinite k] [Finite D]
    {x : D → valuation_ring_structure p (𝒞.θ ⊕ 𝒞.η) k} (hx : ∀ j, 𝒞.frame_structure_ideal_saturation_main_theorems (x j)) {g e b b' : ℕ} (hb : b ≤ b')
    (depth_bound_hypothesis : b = b' ∨ 0 < b ∨ g < e) (hp : b' + c < p) {P : 𝒞.Φ → computable_with_exp_bound k 𝒞.depth}
    (hP : 𝒞.cone_evaluation_cross_scale_structure x g (p * e + b) P) :
    ∃ P' : 𝒞.Φ → computable_with_exp_bound k 𝒞.depth, 𝒞.cone_evaluation_cross_scale_structure x g (p * e + b') P' ∧
      ∀ f, (P' f).totalDegree ≤ p * (e + 1) := by
  have hQ : ∃ Q : 𝒞.Φ → computable_with_exp_bound k 𝒞.depth, 𝒞.cone_evaluation_cross_scale_structure x g (p * e + b') Q := by
    rcases depth_bound_hypothesis with rfl | depth_bound_hypothesis
    · exact ⟨P, hP⟩
    have hw : ¬ p ∣ p * e + b ∨ p * g < p * e + b := by
      refine depth_bound_hypothesis.imp (fun h0 hdvd => ?_) fun independent_on_Z => ?_
      · have := Nat.le_of_dvd h0 ((Nat.dvd_add_right (dvd_mul_right p e)).mp hdvd)
        omega
      · have := Nat.mul_lt_mul_of_pos_left independent_on_Z (Fact.out : p.Prime).pos
        omega
    have h := h_module_closure 𝒞 p k D x g (p * e + b) (b' - b) P (fun j => ?_) hP
    · rwa [add_assoc, Nat.add_sub_cancel' hb] at h
    · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
      exact hoff 𝒞 p k (x j) g _ (P f) (hx j).1 (hP.homogeneous f) (hP.power_bound_U_sixty f) hf hw
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨P', hP', total_coeff_degree⟩ := h_main_bound_3 𝒞 c hc p k D x g _ Q hx hQ
  refine ⟨P', hP', fun f => (total_coeff_degree f).trans ?_⟩
  rw [mul_add, mul_one]
  omega

theorem opaque_fn_a_satisfies_opaque_property_under_hypotheses (valuation_bound_estimate_discriminant_solution_decomposition : cone_proliferation_with_infinite_field) (associated_of_dvd_2 : separable_root_solution_existence)
    (h_main_bound_3 : degree_bound_reduction) (hoff : weighted_homogeneous_nonvanishing_graded_kernel_cone) (h_module_closure : degree_increment) :
    bound_prop_with_constant_c max_p1_b_plus_c := by
  intro 𝒞 g e b b' p₁ c hg ⟨root, q, bounded_integral_power_and_root, hq, h_q_bound_4, hA⟩ hc hb depth_bound_hypothesis d p _ hp x hx
  obtain ⟨c₀, hc₀⟩ := valuation_bound_estimate_discriminant_solution_decomposition 𝒞
  obtain ⟨hsep, witness_second_sep⟩ := hA p ((le_max_left _ _).trans_lt hp)
  obtain ⟨P, hP⟩ := associated_of_dvd_2 𝒞 p _ root q g (p * e + b) c₀ bounded_integral_power_and_root hq h_q_bound_4 hsep (fun ω hω => by
    obtain ⟨𝒮, 𝒜, hρ, hdim, hw⟩ := witness_second_sep ω hω
    rw [← hdim]
    exact hc₀ p _ _ 𝒮 𝒜 _ hρ (hdim ▸ hg) hw) _ x hx
  obtain ⟨P', h, total_coeff_degree⟩ := polynomial_degree_reduction h_main_bound_3 hoff h_module_closure hc hx hb depth_bound_hypothesis
    ((le_max_right _ _).trans_lt hp) hP
  exact ⟨P', fun f => ⟨h.homogeneous f, total_coeff_degree f, h.power_bound_U_sixty f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem opaque_fn_b_satisfies_opaque_property2_from_opaque_property (h : bound_prop_with_constant_c max_p1_b_plus_c) :
    bound_prop_with_parameter_s max_p1_b_plus_s_squared :=
  fun 𝒞 g e b b' p₁ s hg hA hs =>
    h 𝒞 g e b b' p₁ (s * s) hg hA (cone_property_from_square hs)

theorem opaque_fn_a_satisfies_opaque_property2_under_hypotheses (h_main_bound_3 : degree_bound_reduction) (hoff : weighted_homogeneous_nonvanishing_graded_kernel_cone)
    (h_module_closure : degree_increment) : bound_prop_composition max_p1_b_plus_c := by
  intro 𝒞 g e b b' c p₁ hS hc hb depth_bound_hypothesis d p _ hp x hx
  obtain ⟨P, total_coeff_degree, kernel_nonzero, analyticity_hyp_2⟩ := hS d p ((le_max_left _ _).trans_lt hp) x hx
  obtain ⟨P', h, total_coeff_degree⟩ := polynomial_degree_reduction h_main_bound_3 hoff h_module_closure hc hx hb depth_bound_hypothesis
    ((le_max_right _ _).trans_lt hp) ⟨fun f => (total_coeff_degree f).1, fun f => (total_coeff_degree f).2.2, kernel_nonzero,
      fun S _ _ y hy => (analyticity_hyp_2 S y hy).1, fun S _ _ y hy => (analyticity_hyp_2 S y hy).2⟩
  exact ⟨P', fun f => ⟨h.homogeneous f, total_coeff_degree f, h.power_bound_U_sixty f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

end bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure
