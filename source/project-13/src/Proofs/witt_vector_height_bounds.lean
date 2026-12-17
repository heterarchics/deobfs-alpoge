import Proofs.mv_polynomial_weight_setup

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace index_trichotomy

theorem weighted_set_monotone (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end index_trichotomy

theorem lifting_property_witt_polynomial_filtration_height_bounds_3 (h₁ : null_space_monotonicity) (h₂ : witt_vector_inequality_under_map_filtration_height_bounds_2) (h₃ : witt_vector_eval_commute)
    (h₄ : witt_poly_ghost_components)
    (h₅ : evaluation_compatibility_under_map_filtration_height_bounds) (h₆ : variable_map_preserves_X) (h₇ : eval2_rename_witt_vector_compatibility_filtration_height_bounds_2) : lifting_property_witt_polynomial_filtration_height_bounds_2 := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl : ι → triple_sum_type ι s) with hψ
  have degree_le_x : k ≤ k' := by omega
  have hd : (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k).map ψ.toLinearMap ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : triple_sum_type ι s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
    have := (h₂ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι (triple_sum_type ι s) n Sum.inl 1 1 1 k zero_le_one
        (fun _ => by simp)).1
    simpa using this
  have hd' : (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k).map ψ.toLinearMap ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : triple_sum_type ι s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k' :=
    hd.trans (index_trichotomy.weighted_set_monotone p _ _ _ (by exact_mod_cast degree_le_x))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C)
      (teichm_ller_lift p (fun _ : triple_sum_type ι s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (mv_polynomial_substitution_map ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i)) := fun i =>
    h₇ p ι (triple_sum_type ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι (triple_sum_type ι s) κ (pair_sum_type κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : triple_sum_type ι s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
        (mv_polynomial_substitution_map ρ u m i))
    degree_le_x hr
  have is_unit_preserved_under_ring_map := h₁ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι (triple_sum_type ι s) κ (pair_sum_type κ s) Unit n k k' s ψ _ _ τ
      (weight_function_triple τ) γ
    (fun j => γ j / 2) (fun j _ => map_stab p _ _ (X (u j)) ^ g j)
    (fun j _ => map_stab p _ _ (X (variable_index_map_filtration_height_bounds u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ p_adic_null_submodule p n k' (mv_polynomial_substitution_map ρ u m) (variable_index_map_filtration_height_bounds u s) g (weight_function_triple τ)
        (fun j => γ j / 2) s :=
      is_unit_preserved_under_ring_map (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι (triple_sum_type ι s) n Sum.inl τ (weight_function_triple τ) (1 / 2) (γ j)
        (by norm_num)
      (fun l => by simp [weight_function_triple]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (map_stab p _ _ (X (u j)) ^ g j) = map_stab p (fun _ : triple_sum_type ι s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : variable_index_map_filtration_height_bounds u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [variable_index_map_filtration_height_bounds, hj]
    rw [hb]
    refine h₄ p (triple_sum_type ι s) (pair_sum_type κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩)
        (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [mv_polynomial_substitution_map]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant MvPolynomial NumberField height_bound_monomial_system

private lemma bound_x_by_half_J {x t J L : ℝ} (left_kernel_of_one_minus_eps : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem height_bound_for_triple_sum_elimination : archimedean_bound_under_construction := by
  intro F _ _ ι s J z u τ U V left_kernel_of_one_minus_eps hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change log_house (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change log_house (U j) ≤ 1 / 4 * (2 * J)
      exact bound_x_by_half_J left_kernel_of_one_minus_eps hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change log_house (V j) ≤ 1 / 4 * (2 * J)
      exact bound_x_by_half_J left_kernel_of_one_minus_eps hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant MvPolynomial NumberField height_bound_monomial_system

namespace height_bound_algebraic_independence

variable {F : Type} [Field F] [NumberField F]

theorem nonneg_height_bound_monomial_system_2 (x : 𝓞 F) : 0 ≤ log_house x :=
  Real.log_nonneg (le_max_left _ _)

theorem valuation_zero_valuation_coeff_bounds : log_house (0 : 𝓞 F) = 0 := by
  simp [log_house, house]

theorem valuation_neg_one : log_house (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [log_house, h]

theorem rename_coeff_injective {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem height_bound_rename_valuation_coeff_bounds {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (left_kernel_of_one_minus_eps : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : bounded_polynomial_condition_algebraic_number_theory_minkowski_3 k Q J P) :
    bounded_polynomial_condition_algebraic_number_theory_minkowski_3 (degree_bound_sq_filtration_height_bounds k) Q' (2 * J) (rename (Sum.inl : ι → triple_sum_type ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold degree_bound_sq_filtration_height_bounds
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * log_house x ≤ J → (Q' : ℝ) * log_house x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * log_house x ≤ Q * log_house x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (nonneg_height_bound_monomial_system_2 x)
      linarith
    rcases rename_coeff_injective Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, valuation_zero_valuation_coeff_bounds]; linarith

theorem coeff_of_linear_binomial {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w)
    (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have h_idempotent_eq : (X y * X w : MvPolynomial σ (𝓞 F)) =
      monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, h_idempotent_eq, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end height_bound_algebraic_independence

open height_bound_algebraic_independence in
theorem trivial_reflexive_eq_conclusion : auxiliary_polynomial_construction_filtration_height_bounds := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ left_kernel_of_one_minus_eps hρ hm i
  rcases i with i | j
  · refine ⟨height_bound_rename_valuation_coeff_bounds hk hQ left_kernel_of_one_minus_eps (ρ i) (hρ i).1, ?_⟩
    simp only [mv_polynomial_substitution_map, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [mv_polynomial_substitution_map, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold degree_bound_sq_filtration_height_bounds; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold degree_bound_sq_filtration_height_bounds; nlinarith
    · simp only [mv_polynomial_substitution_map, Sum.elim_inr]
      rcases coeff_of_linear_binomial (m j) (x := (Sum.inl (u j) : triple_sum_type ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, valuation_neg_one]; linarith
      · rw [h, valuation_zero_valuation_coeff_bounds]; linarith
    · simp [mv_polynomial_substitution_map, triple_sum_elim, (hm j).1]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open NumberField

private theorem p_adic_val_mul_le (a b : ℤ) : bounded_height_framework.negation_vector (a * b) ≤ bounded_height_framework.negation_vector a + bounded_height_framework.negation_vector b := by
  unfold bounded_height_framework.negation_vector
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem ideal_norm_mul_le {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    normalized_norm (x * y) ≤ normalized_norm x + normalized_norm y := by
  unfold normalized_norm
  rw [map_mul, ← add_div]
  gcongr
  exact p_adic_val_mul_le _ _

private theorem height_of_product_le_sum_of_heights_filtration_height_bounds {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α]
    (t : Finset α)
    (f : α → 𝓞 F) : normalized_norm (∏ i ∈ t, f i) ≤ ∑ i ∈ t, normalized_norm (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [normalized_norm, bounded_height_framework.negation_vector]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (ideal_norm_mul_le _ _).trans (add_le_add le_rfl ih)

private theorem discriminant_equals_eight_k_squared (k : ℕ) : (degree_bound_sq_filtration_height_bounds k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [degree_bound_sq_filtration_height_bounds]

theorem auxiliary_construction_property_filtration_height_bounds_3 : combined_height_and_nonvanishing_property := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk left_kernel_of_one_minus_eps hL h_recursive_bound hM h_main hm
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_k_pos : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, h_n⟩ := h_recursive_bound j hj
    obtain ⟨-, h_u_exists_4, nonvanishing_log_representation, -⟩ := hm ⟨j, hj⟩
    have existence_special_eigenvector : triple_sum_elim z U V (variable_index_map_filtration_height_bounds u s j) = U ⟨j, hj⟩ := by simp [variable_index_map_filtration_height_bounds, hj, triple_sum_elim]
    rw [existence_special_eigenvector]
    refine ⟨?_, h_u_exists_4, div_nonneg hγ zero_le_two, ?_⟩
    · unfold degree_bound_sq_filtration_height_bounds
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (normalized_norm (U ⟨j, hj⟩) / J) := by
        refine h_n.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (normalized_norm (U ⟨j, hj⟩) / (2 * J)) = g j * (normalized_norm (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [discriminant_equals_eight_k_squared, h3]
      linarith
  · have hsum : ∑ j, normalized_norm (m j) ≤ J := by
      calc ∑ j, normalized_norm (m j) ≤ ∑ _j : Fin s, Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) := by simp
        _ ≤ J := by
          by_cases l_pos : 0 ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) l_pos).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc normalized_norm (M * ∏ j, m j) ≤ normalized_norm M + ∑ j, normalized_norm (m j) :=
          (ideal_norm_mul_le _ _).trans (add_le_add le_rfl (height_of_product_le_sum_of_heights_filtration_height_bounds _ _))
      _ ≤ k * J + J := add_le_add h_main hsum
      _ ≤ (degree_bound_sq_filtration_height_bounds k : ℝ) * (2 * J) := by
        rw [discriminant_equals_eight_k_squared]
        nlinarith [mul_nonneg (sub_nonneg.2 from_membership) left_kernel_of_one_minus_eps.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 from_membership) (sub_nonneg.2 from_membership)) left_kernel_of_one_minus_eps.le]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end
