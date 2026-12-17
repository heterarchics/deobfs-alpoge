module
public import Proofs.algebraic_dependence_iteration_bounds
public import Proofs.alg_indep_extension
public import Proofs.close_integral_pairs
public import Proofs.valuation_ideal_generators

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace implication_to_derivation_height_main_4
variable {G : ℕ → ℕ}

abbrev alg_indep_pack {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] (y : τ → K)
    (h : AlgebraicIndependent ℚ y) : alg_indep_data_algebraic_independence_bounding := ⟨K, τ, y, h⟩

theorem iterated_factorial_divisibility (hT : derivation_height_bounds G) (hG : good_function_structure_probabilistic_independence_bounds G) {S : number_field_setup} {g : ℕ} {θ : S.k} (hA : S.good_element_transcendence_setup g θ)
    {p q : S.G.pointed_stalk_hom S.E} {x y : Fin (S.r + 1) → S.E} {b b' : Fin (S.r + 1)} (hp : p.compatibility_condition_extension_data_boundedness x) (hq : q.compatibility_condition_extension_data_boundedness y)
    (hxb : x b ≠ 0) (hyb : y b' ≠ 0) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ law_polynomials_finset S) (ha : aeval (Sum.elim x y) d₀ ≠ 0) :
    ∃ P : MvPolynomial (evaluation_term_type S (law_polynomials_finset S)) ℤ, (((2 ^ G (G (G^[8] g))).factorial : ℕ) : S.E) =
      aeval (Sum.elim x y) d₀ * aeval (eval_term S θ (law_polynomials_finset S) x y b b' (aeval (Sum.elim x y) d₀)) P := by
  classical
  obtain ⟨hS, hΛ, K₀, _, _, _, _, Z, orthogonal_pair_l, ζ, T₀, morphism_evaluation_at_points, hloc⟩ := hA
  obtain ⟨_, hD, hL⟩ := hS
  obtain ⟨hθ, ⟨μ, hμ0, mu_factor, mu_property_x⟩, -, hr, -, -, -, -⟩ := hD
  obtain ⟨K₂, _, _, _, _, i, i', s, s', hind, hgen⟩ := algebraic_independence_extension_algebraic_dependence_and_iteration_bounds S hloc morphism_evaluation_at_points.2.1 morphism_evaluation_at_points.2.2.1
  have h_transitive := (step_unconditional_bound_a.valuation_extension_universal S hloc S.E p).ne_zero_of_equiv morphism_evaluation_at_points.2.1 hp hxb
  have h_ne_zero_of_equiv := (step_unconditional_bound_a.valuation_extension_universal S hloc S.E q).ne_zero_of_equiv morphism_evaluation_at_points.2.1 hq hyb
  obtain ⟨h_aeval_zero_23, h_cont_diff, hspec⟩ := hgen b b' h_transitive h_ne_zero_of_equiv
  have homogeneous_submodule_as_span := hspec p q x y hp hq hxb hyb
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  set X₀ : Fin (S.r + 1) → K₂ := fun l => s * (i (ζ l) / i (ζ b))
  set Y₀ : Fin (S.r + 1) → K₂ := fun l => s' * (i' (ζ l) / i' (ζ b'))
  have ha₀ : aeval (Sum.elim X₀ Y₀) d₀ ≠ 0 := fun h0 => ha (by
    have := homogeneous_submodule_as_span (MvPolynomial.map (algebraMap S.k S.E) d₀) (by rw [aeval_map_algebraMap]; exact h0)
    rwa [aeval_map_algebraMap] at this)
  have x0_ne_zero : X₀ b ≠ 0 := by
    simp only [X₀, div_self ((map_ne_zero i).2 h_transitive), mul_one]
    exact hind.ne_zero (Sum.inl (Sum.inr ()))
  have h_y0_ne_zero : Y₀ b' ≠ 0 := by
    simp only [Y₀, div_self ((map_ne_zero i').2 h_ne_zero_of_equiv), mul_one]
    exact hind.ne_zero (Sum.inr (Sum.inr ()))
  have hmem := inverse_in_adjoin_integral_element S hθ (law_poly_mem_finset S) h_aeval_zero_23 h_cont_diff (hΛ b) (hΛ b') x0_ne_zero h_y0_ne_zero ha₀
  set evaluate_y_over_D : (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit) → K₂ :=
    Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ => s) (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ => s')
  let lie_algebra_map_structure := alg_indep_pack evaluate_y_over_D (hind.restrictScalars (algebraMap ℚ S.E).injective)
  have hA := hT.1.height_closed_under_ring_ops
  have h4 : ∀ c, 4 ≤ G c := fun c => by have := lower_bound_linear_growth_derivations_and_transcendence hG c; omega
  have h_g_dominates : g ≤ G g := (place_transfer_via_polynomial.grow_gt_id hG g).le
  have hθs : bounded_dependence_with_constant g lie_algebra_map_structure.y (algebraMap S.k K₂ θ) := constants_algebraically_independent _ hμ0 mu_factor mu_property_x
  have hypothesis_name : ∀ (f : K₀ →ₐ[S.E] K₂) (j : T₀ → (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit)), Function.Injective j →
      (∀ t, evaluate_y_over_D (j t) = f (ζ t)) → ∀ (c : K₂), bounded_dependence_with_constant 2 lie_algebra_map_structure.y c →
      ∀ o, ∀ l, bounded_dependence_with_constant (G^[4] g) lie_algebra_map_structure.y (c * (f (ζ l) / f (ζ o))) := by
    intro f j hj h_im_le_flatness c hc o l
    have hz : ∀ m, bounded_dependence_with_constant g lie_algebra_map_structure.y (f (ζ m)) := fun m =>
      algebraic_independence_sum_extension (f : K₀ →+* K₂) (w := fun t : T₀ => ζ t) j hj h_im_le_flatness (morphism_evaluation_at_points.2.2.2 m)
    have hinv := size_bound_class.inverse_and_integer_relation_preservation.mem_inv_x hA (hz o)
    have h1 := (hA lie_algebra_map_structure (G g) _ _ ((hz l).mono h_g_dominates) hinv).2.1
    have h2 := (hA lie_algebra_map_structure (G (G g)) _ _ (hc.mono ((h4 _).trans' (by omega))) h1).2.1
    rw [div_eq_mul_inv]
    refine h2.mono ?_
    exact iterate_monotone_in_argument hG g (i := 3) (j := 4) (by omega)
  have hXs : ∀ l, bounded_dependence_with_constant (G^[4] g) lie_algebra_map_structure.y (X₀ l) :=
    hypothesis_name i (fun t => Sum.inl (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s
      (algebraic_dependence_degree_two_algebraic_dependence_and_iteration_bounds evaluate_y_over_D (Sum.inl (Sum.inr ()))) b
  have h_im_symm : ∀ l, bounded_dependence_with_constant (G^[4] g) lie_algebra_map_structure.y (Y₀ l) :=
    hypothesis_name i' (fun t => Sum.inr (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s'
      (algebraic_dependence_degree_two_algebraic_dependence_and_iteration_bounds evaluate_y_over_D (Sum.inr (Sum.inr ()))) b'
  have hT₀ : T₀.card ≤ S.r + 1 := (Finset.card_le_univ T₀).trans (by simp)
  have hτ : Fintype.card lie_algebra_map_structure.τ ≤ G g := by
    have := lower_bound_linear_growth_derivations_and_transcendence hG g
    simp only [lie_algebra_map_structure, alg_indep_pack, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
    omega
  obtain ⟨bounded_submodule_family, forall_k_prop⟩ := main_algebraic_evaluation hT.1 hG S hL hr lie_algebra_map_structure hτ hθs hXs h_im_symm b b' hd₀
  have g_le_iterate_g : G g ≤ G (G^[8] g) := hG.1 ((place_transfer_via_polynomial.iterate_growth_bound_growing_function_iteration_bounds hG g 8).trans' (by omega))
  obtain ⟨P, hP⟩ := algebraic_element_satisfies_polynomial hT.1 bounded_submodule_family (fun l => (algebraic_dependence_degree_two_algebraic_dependence_and_iteration_bounds evaluate_y_over_D l).mono ((h4 _).trans' (by omega)))
    (hτ.trans g_le_iterate_g) forall_k_prop ha₀ hmem
  exact ⟨P, scalar_tower_transfer S θ (law_polynomials_finset S) b b' d₀ homogeneous_submodule_as_span (mul_ne_zero (mul_ne_zero hxb hyb) ha) _ P hP⟩

theorem aeval_coeff_in_valuation_subring {σ k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) {θ : k}
    (hθ : algebraMap k E θ ∈ O) (q : MvPolynomial (Option σ) ℤ) (α : σ →₀ ℕ) :
    algebraMap k E ((aeval (fun o : Option σ => o.elim (C θ) X) q).coeff α) ∈ O := by
  classical
  induction q using MvPolynomial.induction_on generalizing α with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp [intCast_mem]
    · rw [map_zero]; exact O.zero_mem
  | add p q hp hq => simpa [map_add] using add_mem (hp α) (hq α)
  | mul_X p o hp =>
    rcases o with _ | s
    · rw [map_mul, aeval_X, Option.elim_none, mul_comm, coeff_C_mul, map_mul]
      exact mul_mem hθ (hp α)
    · rw [map_mul, aeval_X, Option.elim_some, coeff_mul_X']
      split_ifs
      · exact hp _
      · rw [map_zero]; exact O.zero_mem

theorem prime_factor_in_valuation_subring {S : number_field_setup} (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.pointed_stalk_hom S.E) :
    ∃ x, p.compatibility_condition_extension_data_boundedness x ∧ S.integral_unital_tuple O x := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have kernel_nonzero : p.1.rep m ≠ 0 := by
    intro h0
    apply (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p).ne_zero_of_equiv
    funext l
    have := hm l (Finset.mem_univ l)
    rw [h0, map_zero] at this
    exact (map_eq_zero O.valuation).1 (le_antisymm this zero_le)
  refine ⟨(p.1.rep m)⁻¹ • p.1.rep, (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p).smul (inv_ne_zero kernel_nonzero), fun l => ?_, m, hΛ m, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀, mul_comm]
    have h1 : O.valuation (p.1.rep m) ≠ 0 := (map_ne_zero _).2 kernel_nonzero
    calc O.valuation (p.1.rep l) * (O.valuation (p.1.rep m))⁻¹
        ≤ O.valuation (p.1.rep m) * (O.valuation (p.1.rep m))⁻¹ := mul_le_mul_left (hm l (Finset.mem_univ l)) _
      _ = 1 := mul_inv_cancel₀ h1
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ kernel_nonzero, map_one]

end implication_to_derivation_height_main_4

open implication_to_derivation_height_main_4 in
theorem alg_indep_main_result : implication_to_derivation_height_main_4 := by
  intro G G' left_kernel_of_one_minus_eps hT S g θ hA
  classical
  have hG := left_kernel_of_one_minus_eps.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h_poly_coeff_nonneg := hA
  obtain ⟨⟨_, hD, hL⟩, hΛ, -⟩ := h_poly_coeff_nonneg
  obtain ⟨-, ⟨μ, hμ0, mu_factor, mu_property_x⟩, -⟩ := hD
  set R := (2 ^ G (G (G^[8] g))).factorial
  have r_nonneg : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_eventually_bound : R ≤ G^[12] g := by
    calc R ≤ G (2 ^ G (G (G^[8] g))) := place_transfer_via_polynomial.factorial_leq_growth hG _
      _ ≤ G (G (G (G (G^[8] g)))) := hG.1 (place_transfer_via_polynomial.two_pow_leq_growth hG _)
      _ = G^[12] g := by simp only [iterate_G_succ (G := G)]
  have h12 : G^[12] g + 2 ≤ G' g := by
    have key : G^[2] (G^[12] g) ≤ G' g := by
      rw [← Function.iterate_add_apply]
      exact place_transfer_via_polynomial.iterate_bound_under_domination left_kernel_of_one_minus_eps g (by norm_num)
    change G (G (G^[12] g)) ≤ G' g at key
    have a1 := place_transfer_via_polynomial.grow_gt_id hG (G^[12] g)
    have a2 := place_transfer_via_polynomial.grow_gt_id hG (G (G^[12] g))
    omega
  have iterate_growth_bound_3 : g ≤ G' g := (place_transfer_via_polynomial.iterate_growth_bound_growing_function_iteration_bounds hG g 12).trans' (by omega) |>.trans (by omega)
  refine ⟨{algebraMap S.k S.E θ, (R : S.E)⁻¹}, ⟨(Finset.card_le_two).trans (by omega), fun t ht => ?_⟩,
    fun O hO => ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨μ, hμ0, mu_factor.mono iterate_growth_bound_3, (ring_hom_commutes_with_aeval_derivation_aeval_identities (algebraMap S.k S.E) (fun _ => θ) μ).symm.trans
        (by rw [mu_property_x, map_zero])⟩
    · rw [Finset.mem_singleton.1 ht]
      refine ⟨C (R : ℤ) * X () - 1, fun h0 => ?_, ?_, ?_⟩
      · have := congrArg (MvPolynomial.eval fun _ : Unit => (0 : ℤ)) h0
        simp at this
      · have h1 : bounded_height_number_field_structure (G^[12] g) (C (R : ℤ) : MvPolynomial Unit ℤ) := size_bound_constant _ (by
          have := Nat.lt_two_pow_self (n := G^[12] g)
          simp only [Int.natAbs_natCast]
          omega)
        exact (((h1.mul (poly_variable_degree_bound ())).sub_2 (one_is_approximable_at_every_degree _))).mono (by omega)
      · simp [r_nonneg]
  have h_theta_in_o : algebraMap S.k S.E θ ∈ O := hO _ (Finset.mem_insert_self _ _)
  have h_o_exists : (R : S.E)⁻¹ ∈ O := hO _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have mul_inv_cancel_3 : O.valuation (R : S.E) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 h_o_exists
    have h2 : O.valuation (R : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O R)
    have h3 := congrArg O.valuation (mul_inv_cancel₀ r_nonneg)
    rw [map_mul, map_one] at h3
    refine le_antisymm h2 ?_
    by_contra h4
    exact absurd h3 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4)))
  have hcoeff : ∀ j l, ∀ t ∈ (S.G.law j l).coeffs, algebraMap S.k S.E t ∈ O := by
    intro j l t ht
    obtain ⟨α, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ht
    obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact aeval_coeff_in_valuation_subring O h_theta_in_o q α
  have log_bound_2 : ∀ (p q : S.G.pointed_stalk_hom S.E) x y, p.compatibility_condition_extension_data_boundedness x → q.compatibility_condition_extension_data_boundedness y → S.integral_unital_tuple O x → S.integral_unital_tuple O y →
      ∃ j, S.integral_unital_tuple O fun l => aeval (Sum.elim x y) (S.G.law j l) := by
    intro p q x y hp hq hx hy
    obtain ⟨h_x_ne_zero, b, -, hxb⟩ := hx
    obtain ⟨h_key_input, b', -, hyb⟩ := hy
    have h_elim_mem : ∀ s, Sum.elim x y s ∈ O := by rintro (s | s) <;> simp [h_x_ne_zero, h_key_input]
    have corollary_Q : x b ≠ 0 := fun h => by simp [h] at hxb
    have b_zero_eq : y b' ≠ 0 := fun h => by simp [h] at hyb
    obtain ⟨j₁, l₁, h₁⟩ := S.G.complete _ p q x y hp hq
    obtain ⟨⟨j, l⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin S.G.n × Fin (S.r + 1) => O.valuation (aeval (Sum.elim x y) (S.G.law p.1 p.2)))
      ⟨(j₁, l₁), Finset.mem_univ _⟩
    set a := aeval (Sum.elim x y) (S.G.law j l)
    have ha : a ≠ 0 := by
      intro h0
      have k_nonneg : O.valuation a = 0 := by rw [h0, map_zero]
      have := hmax (j₁, l₁) (Finset.mem_univ _)
      rw [k_nonneg] at this
      exact h₁ ((map_eq_zero O.valuation).1 (le_antisymm this zero_le))
    have h_aeval_integral : ∀ j' l', aeval (Sum.elim x y) (S.G.law j' l') ∈ O := fun j' l' =>
      def_main_prop_9.aeval_in_valuation_subring_mv_poly_coefficient_bounds O _ (hcoeff j' l') h_elim_mem
    obtain ⟨P, hP⟩ := iterated_factorial_divisibility hT hG hA hp hq corollary_Q b_zero_eq (law_poly_mem_finset S j l) ha
    have valuation_inv_mem : ∀ t : S.E, O.valuation t = 1 → t⁻¹ ∈ O := fun t ht =>
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, ht, inv_one])
    have hav : O.valuation a ≠ 0 := (map_ne_zero _).2 ha
    have integral_g_j : ∀ i, eval_term S θ (law_polynomials_finset S) x y b b' a i ∈ O := by
      rintro (_ | _ | s | (_ | _) | d)
      · exact h_aeval_integral j l
      · exact h_theta_in_o
      · exact h_elim_mem s
      · exact valuation_inv_mem _ hyb
      · exact valuation_inv_mem _ hxb
      · obtain ⟨⟨j', l'⟩, -, hd⟩ := Finset.mem_image.1 d.2
        change aeval (Sum.elim x y) d.1 / a ∈ O
        rw [← hd, ← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hav)]
        exact hmax (j', l') (Finset.mem_univ _)
    have h_prime_ideal : ∀ Q : MvPolynomial (evaluation_term_type S (law_polynomials_finset S)) ℤ, aeval (eval_term S θ (law_polynomials_finset S) x y b b' a) Q ∈ O := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp [intCast_mem]
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (integral_g_j i)
    have h1 : O.valuation (aeval (eval_term S θ (law_polynomials_finset S) x y b b' a) P) ≤ 1 := (O.valuation_le_one_iff _).2 (h_prime_ideal P)
    have h2 := congrArg O.valuation hP
    rw [map_mul, mul_inv_cancel_3] at h2
    have h3 : O.valuation a ≤ 1 := (O.valuation_le_one_iff _).2 (h_aeval_integral j l)
    have boolean_component_weight : O.valuation a = 1 := by
      refine le_antisymm h3 ?_
      by_contra h4
      exact absurd h2 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4))).symm
    exact ⟨j, fun l' => h_aeval_integral j l', l, hΛ l, boolean_component_weight⟩
  refine ⟨fun j l α => ?_, ?_, log_bound_2⟩
  · obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact aeval_coeff_in_valuation_subring O h_theta_in_o q α
  · obtain ⟨x, hx, hxp⟩ := prime_factor_in_valuation_subring hΛ O 0
    obtain ⟨j, hj⟩ := log_bound_2 0 0 x x hx hx hxp hxp
    have h0 := close_integral_pairs.difference_vanishes_on_law hx hx hj
    rw [sub_self] at h0
    exact ⟨_, h0, hj⟩

end valuation_height_bounds_4.derivation_height_main
