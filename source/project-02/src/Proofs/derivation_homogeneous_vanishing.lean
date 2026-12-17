module
public import Proofs.homogeneous_vanishing_heights
public import Proofs.poly_box_homogenization
public import Proofs.derivation_adjoin_membership
public import Proofs.polynomial_log_height_2
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial Module bounded_height_framework.effective_nullstellensatz_projective bounded_height_framework.V.algebraic_independence_bounding

namespace homogeneous_vanishing_height_bounds

variable {k : Type} [Field k] {r : ℕ}

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem derivation_expansion_via_homogeneous_polynomials {L : Type} [Field L] [Algebra k L] {M : ℕ} {c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (c l).IsHomogeneous M) (b : Fin (r + 1)) {x : Fin (r + 1) → L} (hb : x b ≠ 0)
    (delta_bound_hypothesis : ratio_expression M c ∅ b x x = 0) (y : Fin (r + 1) → L) :
    ratio_expression M c ∅ b x y =
      ∑ l, aeval (fun j => x j / x b) (c l) * ((y l * x b - x l * y b) / x b ^ 2) := by
  have hx : x = x b • fun j => x j / x b := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ l, aeval x (c l) = x b ^ M * aeval (fun j => x j / x b) (c l) := fun l => by
    conv_lhs => rw [hx]
    exact aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hc l) _ _
  simp only [ratio_expression, Finset.notMem_empty, if_false, mul_one] at delta_bound_hypothesis ⊢
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero _ hb)] at delta_bound_hypothesis
  simp only [homogeneous_form_eval_diophantine_approximation_main_2] at delta_bound_hypothesis ⊢
  have not_lt_hyp : ∑ l, aeval (fun j => x j / x b) (c l) * x l = 0 := by
    have : ∑ l, x b ^ M * aeval (fun j => x j / x b) (c l) * x l =
        x b ^ M * ∑ l, aeval (fun j => x j / x b) (c l) * x l := by
      rw [Finset.mul_sum]; simp only [mul_assoc]
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ hb)] at delta_bound_hypothesis
    exact delta_bound_hypothesis
  have hsplit : ∑ l, aeval (fun j => x j / x b) (c l) * ((y l * x b - x l * y b) / x b ^ 2) =
      (∑ l, aeval (fun j => x j / x b) (c l) * y l) / x b -
        y b / x b ^ 2 * ∑ l, aeval (fun j => x j / x b) (c l) * x l := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [hsplit, not_lt_hyp, mul_zero, sub_zero, Finset.sum_div]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

private theorem projective_coordinate_invariance {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : abelian_function_data ρ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (r + 1) → L} (h : trivial_square_zero_spec ρ x y) {b : Fin (r + 1)} (hb : x b ≠ 0) :
    trivial_square_zero_spec ρ (fun j => x j / x b) (fun l => (y l * x b - x l * y b) / x b ^ 2) := by
  obtain ⟨hx0, hx⟩ := h
  have hsx : (fun j => x j / x b) = (x b)⁻¹ • x := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  refine ⟨fun h0 => hb ?_, fun i => ?_⟩
  · have := congrFun h0 b
    simpa [hb] using this
  obtain ⟨e, he⟩ := hρ i
  have h_congruence : ∑ l, x l * aeval x (pderiv l (ρ i)) = e * aeval x (ρ i) := by
    have := congrArg (aeval x) he.sum_X_mul_pderiv
    simpa [map_sum, nsmul_eq_mul] using this
  refine ⟨?_, ?_⟩
  · rw [hsx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds he, (hx i).1, mul_zero]
  · have hd : ∀ l, (pderiv l (ρ i)).IsHomogeneous (e - 1) := fun l => he.pderiv (i := l)
    have hs : ∀ l, aeval (fun j => x j / x b) (pderiv l (ρ i)) = (x b)⁻¹ ^ (e - 1) * aeval x (pderiv l (ρ i)) :=
      fun l => by rw [hsx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hd l)]
    simp only [hs]
    have h1 := (hx i).2
    have h2 : ∑ l, x l * aeval x (pderiv l (ρ i)) = 0 := by rw [h_congruence, (hx i).1, mul_zero]
    have : ∑ l, (y l * x b - x l * y b) / x b ^ 2 * ((x b)⁻¹ ^ (e - 1) * aeval x (pderiv l (ρ i))) =
        (x b)⁻¹ ^ (e - 1) / x b * ∑ l, y l * aeval x (pderiv l (ρ i)) -
          (x b)⁻¹ ^ (e - 1) * y b / x b ^ 2 * ∑ l, x l * aeval x (pderiv l (ρ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [this, h1, h2, mul_zero, mul_zero, sub_zero]

private theorem derivation_form_equals_bilinear_form {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data_structure_derivation_height_main ρ) {L : Type}
    [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L} (hx : ω.base_point_condition o x) (a : Fin ω.g) (D : L → L) :
    ω.gen_element_of_index_schanuel_main_existence a o x D = ratio_expression ω.M (ω.c a o) ∅ o x (fun l => D (x l)) := by
  simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, ratio_expression, hx.2.1]

private theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations {L : Type} [Field L] [Algebra k L] (D : Derivation k L L) (x : Fin (r + 1) → L)
    (p : MvPolynomial (Fin (r + 1)) k) : D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

private theorem derivation_jacobian_formula {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0) (D : Derivation k L L) :
    trivial_square_zero_spec ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations, h i, map_zero]⟩⟩

end homogeneous_vanishing_height_bounds

open homogeneous_vanishing_height_bounds in
theorem full_structural_transfer_property_holds : homogeneous_vanishing_height_bounds := by
  intro h_intro_var_19 hT G G' left_kernel_of_one_minus_eps h_left_kernel_2 computable_expression h_size_param S hΛ K _ _ o ζ hζ g m n θ ρ₁ law hθ hex hmn h_psi_prop_5 h_ih_result_5 term_nqxpzj hls analyticity_hyp
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have h_inj_result : Lift G G' := level_relation.lift (i := 0) left_kernel_of_one_minus_eps
  have hint : ∀ {L : Type} [Field L] (y : Fin (S.r + 1) → L), y ≠ 0 → has_empty_index S.ω.Λ y := fun y hy => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hy
    exact ⟨b, hΛ b, hb⟩
  have morphism_evaluation_at_points : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (ρ₁ i) = 0) → ∃ P : S.G.pointed_stalk_hom S.E, P.compatibility_condition_extension_data_boundedness y :=
    fun y hy0 hy => gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous ((equivalent_vanishing_systems S hΛ h_psi_prop_5 h_ih_result_5 hy0).2 hy) (hint y hy0)
  have h_choose_11 : ∀ i, (ρ₁ i).totalDegree ≤ g := fun i => by
    obtain ⟨q, hq, he⟩ := term_nqxpzj i
    rw [← he]
    exact (homogenization_height_bounds.eval_coeff_total_degree_bound θ q).trans hq.1
  have h_congruence_law : ∀ j l, (law j l).totalDegree ≤ g := fun j l => by
    obtain ⟨q, hq, he⟩ := hls j l
    rw [← he]
    exact (aeval_total_degree_leq θ q).trans hq.1
  obtain ⟨c, h_ce_upper, hcb⟩ := computable_expression S g m n ρ₁ law hΛ h_psi_prop_5 morphism_evaluation_at_points (fun P Q x y _ _ hP hQ => analyticity_hyp P Q x y hP hQ) hmn h_choose_11
    h_congruence_law
  set A := G^[2] g with hA
  have h_ga_le_as : G g + 2 ≤ A := hG.grows_at_least_b_plus_two (G g)
  have hgA : g + 2 ≤ A := (hG.grows_at_least_b_plus_two g).trans (hG.grows_at_least_b_plus_two (G g) |>.trans' (by omega))
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
  have hfin : finrank ℚ S.k ≤ g := finrank_bound_by_natDegree hθ hex
  have place_log_norm_eq : S.r ≤ g := by omega
  have hsum := main_height_sum_bound hG h_left_kernel_2.2.2.2.2.2.2.1 hθ hex hmn term_nqxpzj hls
  have hc1 : ∀ i b l, polynomial_log_height (c i b l) ≤ (A : ℝ) ^ (A + 13) := fun i b l => by
    refine (hcb i b l).2.trans ?_
    calc (G g : ℝ) * _ ≤ (G g : ℝ) * (A : ℝ) ^ (A + 12) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 12) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : G g ≤ A)) (by positivity)
      _ = (A : ℝ) ^ (A + 13) := by ring
  obtain ⟨c', coefficient_result, h_minpoly_height, exists_coefficient_triple⟩ :=
    homogeneous_height_bounded_wronskian c (G g) ((A : ℝ) ^ (A + 13)) (by positivity) (fun i b l => (hcb i b l).1) hc1
  set g₂ := G^[5] g with hg₂
  have homogeneous_ideal_mem : A ≤ G^[4] g := hG.lift_iterate_monotone (by norm_num) le_rfl
  have exp_nilpotent_intertiner : A + A + 15 ≤ G^[4] g := by
    have h1 : A + A ≤ G^[3] g := hG.c_plus_8_le_C (i := 2) le_rfl le_rfl
    have h2 : 15 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.thousand_le_double_iterate g) (by norm_num : 2 ≤ 3))
    exact hG.c_plus_8_le_C (i := 3) h1 h2
  have house_pow_le_pow_house : A ^ (A + A + 15) ≤ g₂ := hG.two_pow_q_le_C (i := 4) homogeneous_ideal_mem exp_nilpotent_intertiner
  have h_c2_bound_2 : A ≤ g₂ := hG.lift_iterate_monotone (by norm_num) le_rfl
  have h_coeff_height_bound : ∀ i b l, polynomial_log_height (c' i b l) ≤ g₂ := fun i b l => by
    refine (h_minpoly_height i b l).trans ?_
    have norm_inv_two_real_le_one : ((S.r + 2 : ℕ) : ℝ) ≤ A := by exact_mod_cast (by omega : S.r + 2 ≤ A)
    have term_rlfrrq : ((G g + 2 : ℕ) : ℝ) ^ (S.r + 1) ≤ (A : ℝ) ^ A :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h_ga_le_as) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    have hf : (A : ℝ) ^ (A + 13) + finrank ℚ S.k ≤ (A : ℝ) ^ (A + 14) := by
      have : (finrank ℚ S.k : ℝ) ≤ (A : ℝ) ^ (A + 13) :=
        (by exact_mod_cast (by omega : finrank ℚ S.k ≤ A) : (finrank ℚ S.k : ℝ) ≤ A).trans
          (le_self_pow₀ (by linarith) (by omega))
      calc _ ≤ 2 * (A : ℝ) ^ (A + 13) := by linarith
        _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 13) := mul_le_mul_of_nonneg_right hA2 (by positivity)
        _ = _ := by ring
    calc ((S.r : ℝ) + 2) * ((G g : ℝ) + 2) ^ (S.r + 1) * ((A : ℝ) ^ (A + 13) + finrank ℚ S.k)
        ≤ (A : ℝ) * (A : ℝ) ^ A * (A : ℝ) ^ (A + 14) := by
          push_cast at norm_inv_two_real_le_one term_rlfrrq
          gcongr
      _ = (A : ℝ) ^ (A + A + 15) := by ring
      _ ≤ g₂ := by exact_mod_cast house_pow_le_pow_house
  have h_total_degree_2 : ∀ i b l, (c' i b l).totalDegree ≤ g₂ := fun i b l =>
    (coefficient_result i b l).totalDegree_le.trans (by omega)
  obtain ⟨N, valuation_bound_submodule_2, hN⟩ := h_size_param g₂ S.k θ S.r hθ (by
    obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_nonneg_12⟩ := hex
    exact ⟨H, h_alg_indep_apply, homogenization_height_bounds.poly_degree_monotone_algebraic_independence_bounding (by omega) h_second_component_24, h_nonneg_12⟩) (by omega)
  have h_n_pos_2 : (N : S.k) ≠ 0 := Nat.cast_ne_zero.2 valuation_bound_submodule_2
  obtain ⟨κ, μ, kappa_eq_mu⟩ := coefficient_matrix_existence h_intro_var_19 hT S hΛ hζ h_psi_prop_5 h_ih_result_5 h_ce_upper
  let c'' : Fin (S.r + 1) → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k :=
    fun i b l => C (N : S.k) * c' i b l
  have complex_sign_to_zmod2 : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) i b, x b ≠ 0 →
      ratio_expression (G g + 1) (c'' i b) ∅ b x y = algebraMap S.k L N *
        ∑ l, aeval (fun j => x j / x b) (c i b l) * ((y l * x b - x l * y b) / x b ^ 2) := by
    intro L _ _ x y i b hb
    rw [← exists_coefficient_triple L x y i b hb]
    simp only [ratio_expression, c'', map_mul, aeval_C, Finset.notMem_empty, if_false, mul_one]
    rw [← mul_div_assoc, Finset.mul_sum]
    simp only [mul_assoc]
  have hν : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b, trivial_square_zero_spec ρ₁ x y → x b ≠ 0 → ∀ i,
      ratio_expression (G g + 1) (c'' i b) ∅ b x y =
        ∑ a, algebraMap S.k L (N * κ i a) * ratio_expression S.ω.M (S.ω.c a b) ∅ b x y := by
    intro L _ _ x y b h hb i
    have hS := transfer_vanishing_pair S h_ih_result_5 h
    have delta_bound_hypothesis : ∀ a, ratio_expression S.ω.M (S.ω.c a b) ∅ b x x = 0 := fun a => by
      have := S.ω.kind_one_indicator L x (fun i => (hS.2 i).1) (hint x hS.1) a b hb
      rwa [hΛ b] at this
    obtain ⟨h1, -⟩ := kappa_eq_mu L _ _ b (projective_coordinate_invariance h_psi_prop_5 h hb) (div_self hb) (by ring)
    rw [complex_sign_to_zmod2 L x y i b hb, h1 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [derivation_expansion_via_homogeneous_polynomials (S.ω.homogeneous a b) b hb (delta_bound_hypothesis a) y, map_mul, map_natCast]
    ring
  have hω : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b, trivial_square_zero_spec ρ₁ x y → x b ≠ 0 → ∀ a,
      ratio_expression S.ω.M (S.ω.c a b) ∅ b x y =
        ∑ i, algebraMap S.k L (μ a i / N) * ratio_expression (G g + 1) (c'' i b) ∅ b x y := by
    intro L _ _ x y b h hb a
    have hS := transfer_vanishing_pair S h_ih_result_5 h
    have delta_bound_hypothesis : ratio_expression S.ω.M (S.ω.c a b) ∅ b x x = 0 := by
      have := S.ω.kind_one_indicator L x (fun i => (hS.2 i).1) (hint x hS.1) a b hb
      rwa [hΛ b] at this
    obtain ⟨-, h2⟩ := kappa_eq_mu L _ _ b (projective_coordinate_invariance h_psi_prop_5 h hb) (div_self hb) (by ring)
    rw [derivation_expansion_via_homogeneous_polynomials (S.ω.homogeneous a b) b hb delta_bound_hypothesis y, h2 a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [complex_sign_to_zmod2 L x y i b hb, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ h_n_pos_2]
  let ω₁ : gluing_data_structure_derivation_height_main ρ₁ :=
    { M := G g + 1
      g := S.r + 1
      c := c''
      Λ := fun _ => ∅
      homogeneous := fun a b l => (coefficient_result a b l).C_mul _
      unit := fun _ _ _ _ _ _ _ _ l hl => absurd hl (Finset.notMem_empty l)
      kind_one_indicator := fun L _ _ x _ _ a b hb => by
        show ratio_expression (G g + 1) (c'' a b) ∅ b x x = 0
        rw [complex_sign_to_zmod2 L x x a b hb]
        simp
      glue := fun L _ _ x y h _ a b b' hb hb' => by
        show ratio_expression (G g + 1) (c'' a b) ∅ b x y = ratio_expression (G g + 1) (c'' a b') ∅ b' x y
        rw [hν L x y b h hb a, hν L x y b' h hb' a]
        refine Finset.sum_congr rfl fun a' _ => ?_
        have hS := transfer_vanishing_pair S h_ih_result_5 h
        have := S.ω.glue L x y hS (hint x hS.1) a' b b' hb hb'
        rw [hΛ b, hΛ b'] at this
        rw [this] }
  have eventually_near_zero_2 : ∀ {L : Type} [Field L] [Algebra S.k L] {o' : Fin (S.r + 1)} {x : Fin (S.r + 1) → L},
      ω₁.base_point_condition o' x → S.ω.base_point_condition o' x ∧ x ≠ 0 := fun {L} _ _ {o'} {x} hx => by
    have hx0 : x ≠ 0 := fun h0 => by simpa [h0] using hx.2.1
    exact ⟨⟨hΛ o', hx.2.1, (equivalent_vanishing_systems S hΛ h_psi_prop_5 h_ih_result_5 hx0).2 hx.2.2⟩, hx0⟩
  have forall_symmetric_matrix : ∀ (L : Type) [Field L] [Algebra S.k L] (o' : Fin (S.r + 1)) (x : Fin (S.r + 1) → L),
      ω₁.base_point_condition o' x → ∀ D : Derivation S.k L L,
      (∀ i, ω₁.gen_element_of_index_schanuel_main_existence i o' x D = ∑ a, algebraMap S.k L (N * κ i a) * S.ω.gen_element_of_index_schanuel_main_existence a o' x D) ∧
      ∀ a, S.ω.gen_element_of_index_schanuel_main_existence a o' x D = ∑ i, algebraMap S.k L (μ a i / N) * ω₁.gen_element_of_index_schanuel_main_existence i o' x D := by
    intro L _ _ o' x hx D
    obtain ⟨hxS, hx0⟩ := eventually_near_zero_2 hx
    have ht := derivation_jacobian_formula hx0 hx.2.2 D
    have hb : x o' ≠ 0 := by rw [hx.2.1]; exact one_ne_zero
    refine ⟨fun i => ?_, fun a => ?_⟩
    · rw [derivation_form_equals_bilinear_form ω₁ hx, hν L x _ o' ht hb i]
      simp only [derivation_form_equals_bilinear_form S.ω hxS]
    · rw [derivation_form_equals_bilinear_form S.ω hxS, hω L x _ o' ht hb a]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun t => algebraMap S.k L (μ a i / N) * t) (derivation_form_equals_bilinear_form ω₁ hx i D).symm
  have h_deformation : ω₁.basis_decomposition_data := fun L _ _ o' x hx D hD l =>
    S.spanning L o' x (eventually_near_zero_2 hx).1 D (fun a => by rw [(forall_symmetric_matrix L o' x hx D).2 a]; simp [hD]) l
  have hclosed : ω₁.ring_like_structure_on_relation := fun L _ _ o' x hx i D D' => by
    have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (E : Derivation S.k L L) (u : S.k) (t : L), E (algebraMap S.k L u * t) = algebraMap S.k L u * E t :=
      fun E u t => by rw [← Algebra.smul_def, E.map_smul, Algebra.smul_def]
    rw [(forall_symmetric_matrix L o' x hx D').1 i, (forall_symmetric_matrix L o' x hx D).1 i, (forall_symmetric_matrix L o' x hx ⁅D, D'⁆).1 i, map_sum, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_scaling_homogeneous_norm_and_integral_dependence, aeval_scaling_homogeneous_norm_and_integral_dependence, ← mul_sub, S.closed L o' x (eventually_near_zero_2 hx).1 a D D']
  obtain ⟨G₁, e, polynomial_model_prop, he⟩ := existence_of_polynomial_model S hΛ h_psi_prop_5 h_ih_result_5 law analyticity_hyp ω₁ (fun _ => rfl) (fun a a' => N * κ a a')
    (fun L _ _ o' x hx a D => (forall_symmetric_matrix L o' x hx D).1 a)
  have hgen : ω₁.good_point_condition_good_points_derivations o ζ := by
    obtain ⟨⟨-, h_eval_at_points, h_surj_prop⟩, hadj, homogeneous_submodule_as_span⟩ := hζ
    have zeta_nonneg : ζ ≠ 0 := fun h0 => by simp [h0] at h_eval_at_points
    refine ⟨⟨rfl, h_eval_at_points, (equivalent_vanishing_systems S hΛ h_psi_prop_5 h_ih_result_5 zeta_nonneg).1 h_surj_prop⟩, hadj, fun L _ _ P q m' hq zero_character_bounded_denominator => ?_⟩
    exact homogeneous_submodule_as_span L ⟨P.1, (equivalent_vanishing_systems S hΛ h_psi_prop_5 h_ih_result_5 P.1.rep_nonzero).2 P.2.1, hint _ P.1.rep_nonzero⟩ q m' hq zero_character_bounded_denominator
  have h_g_dominates : ∀ {x : ℕ}, x ≤ A → x ≤ G' g := fun hx => h_inj_result.le (i := 2) hx (by norm_num)
  refine ⟨ω₁, G₁, e, h_deformation, hclosed, fun _ => rfl, ⟨hθ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hgen, he⟩
  · obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_nonneg_12⟩ := hex
    exact ⟨H, h_alg_indep_apply, homogenization_height_bounds.poly_degree_monotone_algebraic_independence_bounding (h_g_dominates (by omega)) h_second_component_24, h_nonneg_12⟩
  · simpa using h_g_dominates (by omega)
  · exact h_g_dominates (by omega)
  · exact h_g_dominates (x := G g + 1) (by omega)
  · exact h_g_dominates (x := S.r + 1) (by omega)
  · intro i
    obtain ⟨q, hq, he⟩ := term_nqxpzj i
    exact ⟨q, homogenization_height_bounds.poly_degree_monotone_algebraic_independence_bounding (h_g_dominates (by omega)) hq, he⟩
  · intro a b l
    obtain ⟨q, hq, he⟩ := hN (c' a b l) (h_total_degree_2 a b l) (h_coeff_height_bound a b l)
    exact ⟨q, homogenization_height_bounds.poly_degree_monotone_algebraic_independence_bounding (h_inj_result.le (i := 6) le_rfl (by norm_num)) hq, he⟩
  · exact polynomial_model_prop (fun P => ∃ q, bounded_height_number_field_structure g q ∧ aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = P) hls

end valuation_height_bounds_3.derivation_height_main
