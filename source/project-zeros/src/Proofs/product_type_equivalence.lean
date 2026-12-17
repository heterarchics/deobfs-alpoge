module

public import Proofs.lwe_rounding_error
public import Proofs.shear_matrix_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.group_action_independence
public import Proofs.conditional_expectation
public import Proofs.admissible_density_projection
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.product_metric_decomp
public import Proofs.weighted_integral_cone
public import Proofs.additive_combinatorics_sieve
public import Proofs.cone_tendsto_product_dist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
  [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {q : σ → ℕ} [∀ α, NeZero (q α)]


private theorem fst_projection_surjective {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    uniform_fiber_cardinality fun a => (E a).1 := by
  intro c
  have h1 : Nat.card {a // (E a).1 = c} = Nat.card {b : Δ × Φ // b.1 = c} :=
    Nat.card_congr (E.subtypeEquiv fun _ => Iff.rfl)
  have h2 : Nat.card {b : Δ × Φ // b.1 = c} = Fintype.card Φ := by
    rw [Nat.card_congr (⟨fun b => b.1.2, fun f => ⟨(c, f), rfl⟩, fun b => by
      obtain ⟨⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound⟩, hb⟩ := b
      simp only at hb
      subst hb
      rfl, fun _ => rfl⟩ : {b : Δ × Φ // b.1 = c} ≃ Φ)]
    exact Nat.card_eq_fintype_card
  rw [h1, h2, Fintype.card_congr E, Fintype.card_prod, mul_comm]

private theorem snd_projection_surjective {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    uniform_fiber_cardinality fun a => (E a).2 :=
  fst_projection_surjective (E.trans (Equiv.prodComm Δ Φ))

private theorem chinese_remainder_bijectivity_zmod_equidistribution_main {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => zmod_shift_add a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [zmod_shift_add] using this
  · funext i
    simp [zmod_shift_add]

private theorem sum_over_sum_type_equiv_decomposition {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
    [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (e : σ ≃ σ₁ ⊕ σ₀) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (A : product_finite_type → ∀ α, Γ α) (hA : uniform_random_variable A) (u : σ → w.A.M.F)
    (hu : ∀ α, stabilizer_of_coloring (fun o => A o α) (u α) ∧ (u α).step_mean = 0) :
    span_of_finset_pairwise Finset.univ u =
      span_of_finset_pairwise Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ span_of_finset_pairwise Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant)
    ((indep_pi_iff (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨zero_norm_implies_special_property (hu α).2, (hu α).1⟩)
  rw [cone_indep_bounds.finset_sum_embedding e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact finite_sum_sum_type_decompose cone_indep_bounds (u := u ∘ e.symm) (fun s => hmem _)

private theorem transport_leq_under_heq {τ : Type} [Fintype τ] [DecidableEq τ]
    {a : τ → ℕ → ℝ → ℝ≥0} {q₁ : τ → ℕ} [∀ i, NeZero (q₁ i)] {Q Q' : τ → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q' i)]
    (hQ : Q' = Q) (J' : ∀ i, w.field_sieve_data sc (Q' i) (a i)) (J : ∀ i, w.field_sieve_data sc (Q i) (a i))
    (left_kernel_of_one_minus_eps : ∀ i, HEq (J' i) (J i)) (y : approximation_data_field_sieve_construction w (∀ i, ZMod (q₁ i))) {ε : ℝ}
    (h : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun i => (J' i).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y ε) :
    Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun i => (J i).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y ε := by
  subst hQ
  have h_period_domain_exists : J' = J := funext fun i => eq_of_heq (left_kernel_of_one_minus_eps i)
  subst h_period_domain_exists
  exact h

private theorem zero_function_bound {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    (ha : ∀ m μ, a m μ = 0) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) : norm_from_origin (J.Y X) ≤ sc.e := by
  obtain ⟨P, h_weighted_homog_sum, hP⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω (J.names X hX) sc.epsilon_lt_one
  obtain ⟨E, hE⟩ := J.extension_existence_modulus w hX P h_weighted_homog_sum
  have hd := hP E (exceptional_set_density_prop.mono hE (by linarith [sc.tau_positive_2]))
  have h7 := sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  have hlo : sc.lo ≤ (P : ℝ) := (sc.scaled_component_has P h_weighted_homog_sum).1
  have hc : norm_from_origin (w.parallel_set P sc.n a E) ^ 2 = weighted_integral_sum_additive_combinatorics_sieve sc.n a a := by
    rw [← norm_sq_eq_sq_norm, w.triangle_bound P h7 J.iterative_join J.iterative_join (exceptional_set_density_prop.unit_interval_measure hE), cone_eq w.rational_linear_map_integrality hlo J.supp J.supp]
  have h0 : weighted_integral_sum_additive_combinatorics_sieve sc.n a a = 0 := by
    have : a = fun _ _ => 0 := funext fun m => funext fun μ => ha m μ
    subst this
    simp [weighted_integral_sum_additive_combinatorics_sieve]
  have hc0 : norm_from_origin (w.parallel_set P sc.n a E) = 0 := by
    rw [h0] at hc
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc
  have hxc : |norm_from_origin (J.Y X) - norm_from_origin (w.parallel_set P sc.n a E)| ≤ sc.e := by
    rw [← entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P (J.Y X)]
    exact (abs_dist_sub_le _ _ 0).trans hd
  rw [hc0, sub_zero] at hxc
  exact (le_abs_self _).trans hxc

private theorem dist_to_zero_equals_sqrt_sum_sq {τ : Type} [Fintype τ] [DecidableEq τ] {Γ : τ → Type} [∀ j, Fintype (Γ j)]
    (A : product_finite_type → ∀ j, Γ j) (hA : uniform_random_variable A) (u : τ → w.A.M.F)
    (hu : ∀ j, stabilizer_of_coloring (fun o => A o j) (u j) ∧ (u j).step_mean = 0) :
    dist (span_of_finset_pairwise Finset.univ u) 0 = √(∑ j, norm_from_origin (u j) ^ 2) := by
  have hI := ((indep_pi_iff (E := fun j o => A o j)).1 hA).2
  have h0 : ∀ j, (0 : w.A.M.F) ∈ zero_valued_set w.A (fun o => A o j) := fun j => (admissible_set_property w.A _).1
  have hd := (product_dist_and_shift w.A hI (x := u) (x' := fun _ => 0) (fun j => ⟨(hu j).1, (hu j).2⟩) h0).1
  rw [finset_sum_eq_zero_of_all_zero (fun _ _ => rfl)] at hd
  have hn : ∀ k, dist (u k) 0 = norm_from_origin (u k) := fun k => rfl
  simp only [hn] at hd
  rw [← hd, Real.sqrt_sq dist_nonneg]

def pi_zmod_sum_equiv_prod (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) :
    (∀ α, ZMod (q α)) ≃ (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j)))) :=
  (Equiv.piCongrLeft (fun α => ZMod (q α)) e.symm).symm.trans
    (Equiv.sumPiEquivProdPi fun s => ZMod (q (e.symm s)))

theorem fst_proj_is_add_hom (e : σ ≃ σ₁ ⊕ σ₀) :
    uniform_fiber_cardinality fun X : (∀ α, ZMod (q α)) => (pi_zmod_sum_equiv_prod e q X).1 :=
  fst_projection_surjective (pi_zmod_sum_equiv_prod e q)

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem fst_proj_eval (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (i : σ₁) :
    (pi_zmod_sum_equiv_prod e q X).1 i = X (e.symm (Sum.inl i)) := rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem snd_proj_eval (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (j : σ₀) :
    (pi_zmod_sum_equiv_prod e q X).2 j = X (e.symm (Sum.inr j)) := rfl

def lift_from_left_summand (e : σ ≃ σ₁ ⊕ σ₀) (y : approximation_data_field_sieve_construction w (∀ i, ZMod (q (e.symm (Sum.inl i))))) : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)) :=
  preimage_2 (fun X => (pi_zmod_sum_equiv_prod e q X).1) (fst_proj_is_add_hom e) y

def project_to_left_summand (e : σ ≃ σ₁ ⊕ σ₀) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    approximation_data_field_sieve_construction w (∀ i, ZMod (q (e.symm (Sum.inl i)))) :=
  push (preimage_2 (pi_zmod_sum_equiv_prod e q).symm (probabilistic_independence_bounds.equiv_is_valid _) y)

variable {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem lift_preserves_approximation_with_penalty (e : σ ≃ σ₁ ⊕ σ₀) (y : approximation_data_field_sieve_construction w (∀ i, ZMod (q (e.symm (Sum.inl i)))))
    (hp0 : ∀ j m μ, p (e.symm (Sum.inr j)) m μ = 0)
    (hδ : 0 ≤ δ) (h : lwe_rounding_error_bound sc (fun i => p (e.symm (Sum.inl i))) y lo U δ) :
    lwe_rounding_error_bound sc p (lift_from_left_summand e y) lo U (δ + 300 * sc.e) := by
  intro Q _ hQ hQl J
  have h1 := h (fun i => Q (e.symm (Sum.inl i))) (fun i => hQ _) (fun i => hQl _)
    (fun i => J (e.symm (Sum.inl i)))
  refine ⟨fun d => chinese_remainder_bijectivity_zmod_equidistribution_main d, fun A X h_mul_le_16 => ?_⟩
  let E : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
    { toFun := fun pr => (zmod_shift_add pr.1 pr.2, pr.2)
      invFun := fun pr => (fun α => pr.1 α - ((pr.2 α).val : ZMod (Q α)), pr.2)
      left_inv := fun pr => by ext <;> simp [zmod_shift_add]
      right_inv := fun pr => by ext <;> simp [zmod_shift_add] }
  let A' : product_finite_type → ∀ α, ZMod (Q α) := fun o => zmod_shift_add (A o) (X o)
  have hA : uniform_random_variable A := uniform_random_variable.comp h_mul_le_16 (fst_projection_surjective (Equiv.refl _))
  have hA' : uniform_random_variable A' := uniform_random_variable.comp h_mul_le_16 (fst_projection_surjective E)
  have extension_defect : uniform_random_variable fun o => ((pi_zmod_sum_equiv_prod e Q (A o)).1, (pi_zmod_sum_equiv_prod e q (X o)).1) :=
    uniform_random_variable.comp h_mul_le_16 (fst_projection_surjective
      (((pi_zmod_sum_equiv_prod e Q).prodCongr (pi_zmod_sum_equiv_prod e q)).trans (Equiv.prodProdProdComm _ _ _ _)))
  have moller_column_decomposition := h1.2 (fun o => (pi_zmod_sum_equiv_prod e Q (A o)).1) (fun o => (pi_zmod_sum_equiv_prod e q (X o)).1) extension_defect
  have h_chart_def := ((indep_pi_iff (E := fun α o => A o α)).1 hA).1
  have h_indep_pi := ((indep_pi_iff (E := fun α o => A' o α)).1 hA').1
  have hsA := sum_over_sum_type_equiv_decomposition e A hA (fun α => (J α).Y (fun o => A o α))
    (fun α => ⟨(J α).fix _ (h_chart_def α), (J α).mean _ (h_chart_def α)⟩)
  have smooth_affine_space := sum_over_sum_type_equiv_decomposition e A' hA' (fun α => (J α).Y (fun o => A' o α))
    (fun α => ⟨(J α).fix _ (h_indep_pi α), (J α).mean _ (h_indep_pi α)⟩)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ B : product_finite_type → ∀ α, ZMod (Q α), uniform_random_variable B →
      dist (span_of_finset_pairwise Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) 0 ≤
        sc.e * √(Fintype.card σ₀) := by
    intro B hB
    have hB0 : uniform_random_variable fun o => (pi_zmod_sum_equiv_prod e Q (B o)).2 := uniform_random_variable.comp hB (snd_projection_surjective (pi_zmod_sum_equiv_prod e Q))
    have h_indep_pi_family_5 := ((indep_pi_iff (E := fun j o => (pi_zmod_sum_equiv_prod e Q (B o)).2 j)).1 hB0).1
    rw [dist_to_zero_equals_sqrt_sum_sq (fun o => (pi_zmod_sum_equiv_prod e Q (B o)).2) hB0
      (fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j))))
      (fun j => ⟨(J _).fix _ (h_indep_pi_family_5 j), (J _).mean _ (h_indep_pi_family_5 j)⟩)]
    have hle : ∑ j, norm_from_origin ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2 ≤
        (sc.e * √(Fintype.card σ₀)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ j, norm_from_origin ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2
          ≤ ∑ _j : σ₀, sc.e ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (zero_function_bound (J _) (hp0 j) (h_indep_pi_family_5 j)) 2
        _ = sc.e ^ 2 * Fintype.card σ₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact (Real.sqrt_le_sqrt hle).trans (Real.sqrt_sq (mul_nonneg sc.chain_edge_lengths_positive.le (Real.sqrt_nonneg _))).le
  have hz := house_zero_eq_zero_house_function_and_theta_polynomials A hA
  have hz' := house_zero_eq_zero_house_function_and_theta_polynomials A' hA'
  show dist (span_of_finset_pairwise Finset.univ (fun α => (J α).Y (fun o => A o α)) ⊞₂ y.Y _)
    (span_of_finset_pairwise Finset.univ (fun α => (J α).Y (fun o => A' o α)) ⊞₂ y.Y _) ≤ _
  rw [hsA, smooth_affine_space]
  set Y := y.Y fun o => (pi_zmod_sum_equiv_prod e q (X o)).1
  set P₁ := span_of_finset_pairwise Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A o (e.symm (Sum.inl i)))
  set P₁' := span_of_finset_pairwise Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A' o (e.symm (Sum.inl i)))
  set P₀ := span_of_finset_pairwise Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A o (e.symm (Sum.inr j)))
  set box_finset_sum_val := span_of_finset_pairwise Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A' o (e.symm (Sum.inr j)))
  have h_mul_le_mul_18 : dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) ≤ δ * √(Fintype.card σ₁) := moller_column_decomposition
  have reduce_polynomial_identity_to_S : ∀ a b : w.A.M.F, dist ((a ⊞₂ b) ⊞₂ Y) (a ⊞₂ Y) ≤ dist b 0 := fun a b => by
    refine (weighted_triple_approximation.binary_op_lipschitz_left _ _ _).trans ?_
    calc dist (a ⊞₂ b) a = dist (a ⊞₂ b) (a ⊞₂ 0) := by rw [op_zero_right]
      _ ≤ dist b 0 := sieve_projection_bounds.binary_op_lipschitz_left _ _ _
  have distance_triangle_ineq : dist ((P₁ ⊞₂ P₀) ⊞₂ Y) ((P₁' ⊞₂ box_finset_sum_val) ⊞₂ Y) ≤
      sc.e * √(Fintype.card σ₀) + δ * √(Fintype.card σ₁) + sc.e * √(Fintype.card σ₀) := by
    calc _ ≤ dist ((P₁ ⊞₂ P₀) ⊞₂ Y) (P₁ ⊞₂ Y) + dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) + dist (P₁' ⊞₂ Y) ((P₁' ⊞₂ box_finset_sum_val) ⊞₂ Y) :=
          dist_triangle4 _ _ _ _
      _ ≤ _ := by
        gcongr
        · exact (reduce_polynomial_identity_to_S _ _).trans hz
        · rw [dist_comm]; exact (reduce_polynomial_identity_to_S _ _).trans hz'
  refine distance_triangle_ineq.trans ?_
  have hcard : Fintype.card σ = Fintype.card σ₁ + Fintype.card σ₀ := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  have h0 : √(Fintype.card σ₀ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0 : ℝ) ≤ _)])
  have h_coeff_eq_5 : √(Fintype.card σ₁ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₀) : (0 : ℝ) ≤ _)])
  have he := sc.chain_edge_lengths_positive
  have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h_coeff_eq_5 hδ, mul_le_mul_of_nonneg_left h0 he.le]

theorem project_preserves_approximation_with_shrinkage (e : σ ≃ σ₁ ⊕ σ₀) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)]
    (prod_monic : ∀ j, (q (e.symm (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (h_log_ineq_7 : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U)
    (h_approx_conditions_2 : ∀ j, w.field_sieve_data sc (Q₀ j) (p (e.symm (Sum.inr j)))) (h : lwe_rounding_error_bound sc p y lo U δ) :
    lwe_rounding_error_bound sc (fun i => p (e.symm (Sum.inl i))) (project_to_left_summand e y) lo U
      (δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁)) := by
  intro Q₁ _ hQ₁ hq_bound_3 J₁
  by_cases hc : Fintype.card σ₁ = 0
  · have : IsEmpty σ₁ := Fintype.card_eq_zero_iff.1 hc
    refine ⟨fun d => chinese_remainder_bijectivity_zmod_equidistribution_main d, fun A X _ => ?_⟩
    have h_mul_le_16 : (fun o => zmod_shift_add (A o) (X o)) = A := funext fun o => funext fun i => isEmptyElim i
    rw [h_mul_le_16, dist_self, hc]
    simp
  have hc0 : (0 : ℝ) < Fintype.card σ₁ := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hS : ∀ s, NeZero (Sum.elim Q₁ Q₀ s) := fun s => by cases s <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let Q : σ → ℕ := fun α => Sum.elim Q₁ Q₀ (e α)
  have q_ne_zero_x : ∀ α, NeZero (Q α) := fun α => hS (e α)
  let K : ∀ s, w.field_sieve_data sc (Sum.elim Q₁ Q₀ s) (p (e.symm s)) := fun s =>
    Sum.rec (motive := fun s => w.field_sieve_data sc (Sum.elim Q₁ Q₀ s) (p (e.symm s))) (fun i => J₁ i) (fun j => h_approx_conditions_2 j) s
  let J : ∀ α, w.field_sieve_data sc (Q α) (p α) := fun α =>
    cast (congrArg (fun b => w.field_sieve_data sc (Q α) b) (congrArg p (e.symm_apply_apply α))) (K (e α))
  have hJK : ∀ α, HEq (J α) (K (e α)) := fun α => cast_heq _ _
  have h_s_q_le_eta : ∀ s, (q (e.symm s) : ℝ) * sc.T ^ 10 ≤ ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) := by
    intro s; cases s with
    | inl i => exact hQ₁ i
    | inr j => exact prod_monic j
  have hsL : ∀ s, lo ≤ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ∧ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ≤ U := by
    intro s; cases s with
    | inl i => exact hq_bound_3 i
    | inr j => exact h_log_ineq_7 j
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have := h_s_q_le_eta (e α); rwa [e.symm_apply_apply] at this
  have hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := fun α => hsL (e α)
  have h_measure_bound_4 := h Q hQ hQl J
  have h2 := le_map_index h_measure_bound_4 (probabilistic_independence_bounds.equiv_is_valid (pi_zmod_sum_equiv_prod e q).symm)
  have h3 := le_equiv_reindex h2 (pi_zmod_sum_equiv_prod e Q).symm
  have hfst : ∀ (pr : (∀ i, ZMod (Q (e.symm (Sum.inl i)))) × (∀ j, ZMod (Q (e.symm (Sum.inr j)))))
      (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))),
      ((pi_zmod_sum_equiv_prod e Q).symm.symm (zmod_shift_add ((pi_zmod_sum_equiv_prod e Q).symm pr) ((pi_zmod_sum_equiv_prod e q).symm d))).1 =
        zmod_shift_add pr.1 d.1 := by
    intro pr d
    funext i
    have h1 : (pi_zmod_sum_equiv_prod e Q).symm pr (e.symm (Sum.inl i)) = pr.1 i :=
      congrArg (fun z => z.1 i) ((pi_zmod_sum_equiv_prod e Q).apply_symm_apply pr)
    have h2 : (pi_zmod_sum_equiv_prod e q).symm d (e.symm (Sum.inl i)) = d.1 i :=
      congrArg (fun z => z.1 i) ((pi_zmod_sum_equiv_prod e q).apply_symm_apply d)
    show (pi_zmod_sum_equiv_prod e Q).symm pr (e.symm (Sum.inl i)) +
      (((pi_zmod_sum_equiv_prod e q).symm d (e.symm (Sum.inl i))).val : ZMod (Q (e.symm (Sum.inl i)))) = _
    rw [h1, h2]
    rfl
  have h4 := le_fst_projection (fst_projection_fn := fun (a : ∀ i, ZMod (Q (e.symm (Sum.inl i))))
    (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))) => zmod_shift_add a d.1)
    (fun d => chinese_remainder_bijectivity_zmod_equidistribution_main d.1) hfst h3
  have h5 := le_snd_projection (fst_projection_fn := zmod_shift_add) (fun _ _ => rfl) h4
  have hn : corner_distance_structure (push (preimage_2 (pi_zmod_sum_equiv_prod e Q).symm (matrix_word_data.equiv_is_valid (pi_zmod_sum_equiv_prod e Q).symm)
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (approximation_data_field_sieve_construction.iInf_mem_x fun i => (J (e.symm (Sum.inl i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) 0 := by
    intro X₁ hX₁
    obtain ⟨V, hV, v_continuous_on⟩ := exists_independent_rename (∀ j, ZMod (Q (e.symm (Sum.inr j)))) hX₁.1
    have hp : uniform_random_variable (shifted_pair X₁ V) :=
      uniform_random_variable.comp (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hV, hX₁, v_continuous_on⟩) (probabilistic_independence_bounds.equiv_is_valid (Equiv.prodComm _ _))
    rw [push_y_evaluates_component _ X₁ V hp]
    let A : product_finite_type → ∀ α, ZMod (Q α) := fun o => (pi_zmod_sum_equiv_prod e Q).symm (X₁ o, V o)
    have hA : uniform_random_variable A := uniform_random_variable.comp hp (probabilistic_independence_bounds.equiv_is_valid (pi_zmod_sum_equiv_prod e Q).symm)
    have h_chart_def := ((indep_pi_iff (E := fun α o => A o α)).1 hA).1
    have hsplit := sum_over_sum_type_equiv_decomposition e A hA (fun α => (J α).Y (fun o => A o α))
      (fun α => ⟨(J α).fix _ (h_chart_def α), (J α).mean _ (h_chart_def α)⟩)
    have hA1 : ∀ i, (fun o => A o (e.symm (Sum.inl i))) = fun o => X₁ o i := fun i => funext fun o =>
      congrArg (fun z => z.1 i) ((pi_zmod_sum_equiv_prod e Q).apply_symm_apply (X₁ o, V o))
    have h_poly_coeff_nonneg : ∀ j, (fun o => A o (e.symm (Sum.inr j))) = fun o => V o j := fun j => funext fun o =>
      congrArg (fun z => z.2 j) ((pi_zmod_sum_equiv_prod e Q).apply_symm_apply (X₁ o, V o))
    simp only [hA1, h_poly_coeff_nonneg] at hsplit
    have hY : (preimage_2 (pi_zmod_sum_equiv_prod e Q).symm (matrix_word_data.equiv_is_valid (pi_zmod_sum_equiv_prod e Q).symm)
        (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (shifted_pair X₁ V) =
        span_of_finset_pairwise Finset.univ (fun α => (J α).Y (fun o => A o α)) := rfl
    rw [hY, hsplit]
    set P₁ := span_of_finset_pairwise Finset.univ fun i => (J (e.symm (Sum.inl i))).Y fun o => X₁ o i with hP₁
    set P₀ := span_of_finset_pairwise Finset.univ fun j => (J (e.symm (Sum.inr j))).Y fun o => V o j with hP₀
    have p_mem_map_witness : P₁ = (approximation_data_field_sieve_construction.iInf_mem_x fun i => (J (e.symm (Sum.inl i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X₁ := rfl
    have eval_p0_zero : P₀ = (approximation_data_field_sieve_construction.iInf_mem_x fun j => (J (e.symm (Sum.inr j))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y V := rfl
    have h_fixed : stabilizer_of_coloring X₁ P₁ := p_mem_map_witness ▸ (approximation_data_field_sieve_construction.iInf_mem_x fun i => (J (e.symm (Sum.inl i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).fix X₁ hX₁
    have stabilizer_fixed_pt_6 : stabilizer_of_coloring V P₀ := eval_p0_zero ▸ (approximation_data_field_sieve_construction.iInf_mem_x fun j => (J (e.symm (Sum.inr j))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).fix V hV
    have h_step_mean_zero_11 : P₀.step_mean = 0 := eval_p0_zero ▸ (approximation_data_field_sieve_construction.iInf_mem_x fun j => (J (e.symm (Sum.inr j))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).mean V hV
    rw [op_commutativity, projection_ignores_independent_summand v_continuous_on (independent_family_measure.indep_self X₁) (zero_norm_implies_special_property h_step_mean_zero_11) stabilizer_fixed_pt_6 h_fixed,
      sieve_projection_bounds.conditional_expectation_fixpoint h_fixed, ← p_mem_map_witness, dist_self]
  have reduction_coordinate_height_dichotomy := le_monotone_in_delta (le_approximate_triangle h5 hn) (le_of_eq (by ring : δ * √(Fintype.card σ) + 2 * 0 = δ * √(Fintype.card σ)))
  have hfin : δ * √(Fintype.card σ) = δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁) * √(Fintype.card σ₁) := by
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hc0.le), div_mul_cancel₀ _ hc0.ne']
  rw [← hfin]
  have hQe : (fun i => Q (e.symm (Sum.inl i))) = Q₁ := funext fun i => by
    show Sum.elim Q₁ Q₀ (e (e.symm (Sum.inl i))) = Q₁ i
    rw [e.apply_symm_apply]; rfl
  refine transport_leq_under_heq (q₁ := fun i => q (e.symm (Sum.inl i))) hQe (fun i => J (e.symm (Sum.inl i))) J₁
    (fun i => ?_) (project_to_left_summand e y) reduction_coordinate_height_dichotomy
  refine (hJK _).trans ?_
  exact congr_arg_heq K (e.apply_symm_apply (Sum.inl i))

end spectral_character_approximation.zmod_equidistribution_main
