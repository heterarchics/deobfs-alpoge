module
public import Proofs.algebraic_independence_bounding_2
public import Proofs.iterated_partial_derivatives

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding
open diophantine_approximation_height_bounds MvPolynomial iterated_pderiv_height
private theorem lift_lower_bound_algebraic_independence_bounding {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 * (g + 2) ^ (g + 2) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 b))
  have h2 : G (G g) ≤ G' g :=
    (h.1.1.monotone_iterate_of_le_map (hle g) (by norm_num : 2 ≤ 99)).trans (h.2 g)
  have hA : (g + 2) ^ (g + 2) ≤ G g := h.1.2 g
  have hB : (G g + 2) ^ 2 ≤ G (G g) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h.1.2 (G g))
  nlinarith

private theorem gheight_support_bound {τ R : Type} [Fintype τ] [CommSemiring R] {P : MvPolynomial τ R}
    {g : ℕ} (h : P.totalDegree ≤ g) : P.support.card ≤ (g + 1) ^ Fintype.card τ := by
  classical
  let e : (τ → Fin (g + 1)) → τ →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun s => α s
  calc P.support.card ≤ (Finset.univ.image e).card := Finset.card_le_card fun m hm =>
        Finset.mem_image.2 ⟨fun s => ⟨m s, Nat.lt_succ_of_le
          ((finsupp_single_le_sum_iterated_pderiv_height m s).trans ((le_totalDegree hm).trans h))⟩,
          Finset.mem_univ _, by ext s; simp [e]⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (g + 1) ^ Fintype.card τ := by simp

private theorem aeval_monomial_rename {τ σ F : Type} [Field F] (f : τ → σ) (m : τ →₀ ℕ) (a : F) :
    C a * (aeval (fun s => X (f s)) (monomial m (1 : ℤ)) : MvPolynomial σ F) =
      rename f (monomial m a) := by
  rw [aeval_monomial, map_one, one_mul, rename_monomial, monomial_eq, Finsupp.prod_mapDomain_index
    (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private theorem schmidt_step_field {σ F : Type} [Fintype σ] [Field F] [CharZero F]
    (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F) (t : σ → F) {g b : ℕ} (hb : g + 2 * (g * g) ≤ b)
    (hS : S.bounded_complexity_framework g) (h_extra_12 : S.extended_graph_type c t) (hE : has_small_degree_annihilator g (S.higher_power_membership c t)) :
    ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.bounded_complexity_framework b ∧ S'.extended_graph_type c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card) := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_second_component_9, h_coeff_degree_2⟩ := hE
  have hinj : Function.Injective (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) :=
    Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
  set K := rename (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) H with h_k_def
  have hK : main_estimates_and_descent g K := (height_bounded_rename_iff hinj).2 h_second_component_9
  have hK0 : K ≠ 0 := fun h => h_alg_indep_apply (rename_injective _ hinj (h.trans (map_zero _).symm))
  have h_valuation_power : aeval (Sum.elim c t) K = 0 := by
    rw [h_k_def, aeval_rename, Sum.elim_comp_map]
    exact h_coeff_degree_2
  have hKU : ∀ u ∉ S.U, pderiv (Sum.inl u) K = 0 := fun u hu => pderiv_rename_zero_iterated_pderiv_height
    (by rintro (a | a) h; exacts [hu (Sum.inl_injective h ▸ a.2), Sum.inr_ne_inl h]) H
  have opaque_proposition_trivial_proof : ∀ l ∉ S.T, pderiv (Sum.inr l) K = 0 := fun l hl => pderiv_rename_zero_iterated_pderiv_height
    (by rintro (a | a) h; exacts [Sum.inl_ne_inr h, hl (Sum.inr_injective h ▸ a.2)]) H
  have h_bounded_height : ∀ ℓ : List (S.γ ⊕ σ), iterated_pderiv_list ℓ K ≠ 0 → main_estimates_and_descent (g + g * g) (iterated_pderiv_list ℓ K) :=
    fun ℓ h => integrality_degree_monotone_polynomial_homogenization_lift (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((evalList_nonzero_length_le_totalDegree h).trans hK.1)) _) (iterated_derivative_height_bound_iterated_pderiv_height hK hK.1 ℓ)
  by_cases hμ : (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0
  ·
    obtain ⟨ℓ, h_res_eq_zero, h_q_exists_3⟩ := exists_evalList_free_of_vars hK0
    have vars_subset_s : ((iterated_pderiv_list (ℓ.map Sum.inr) K).vars : Set (S.γ ⊕ σ)) ⊆ Set.range Sum.inl := by
      rintro (u | s) boolean_component_weight
      · exact ⟨u, rfl⟩
      · exact absurd (h_q_exists_3 s) (pderiv_ne_zero_of_mem_vars (Finset.mem_coe.1 boolean_component_weight))
    obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range _ Sum.inl Sum.inl_injective vars_subset_s
    have hqb : main_estimates_and_descent (g + g * g) q :=
      (height_bounded_rename_iff Sum.inl_injective).1 (hq ▸ h_bounded_height _ h_res_eq_zero)
    have hq_bound : q.totalDegree ≤ g := by
      rw [← total_degree_rename_injective Sum.inl_injective, hq]
      exact (evalList_totalDegree_le _ _).trans hK.1
    have zero_character_bounded_denominator : q ≠ 0 := by
      rintro rfl
      rw [map_zero] at hq
      exact h_res_eq_zero hq.symm
    have tail_in_u : ∀ u ∉ S.U, pderiv u q = 0 := fun u hu => rename_injective _ Sum.inl_injective (by
      rw [← pderiv_rename Sum.inl_injective, hq, pderiv_commute_evalList, hKU u hu, iterated_pderiv_zero,
        map_zero])
    have hqz : aeval c q = 0 := by
      have : aeval (Sum.elim c t) (iterated_pderiv_list (ℓ.map Sum.inr) K) = 0 := by
        rw [← aeval_aeval_compose_iterated_pderiv_height, aeval_commutes_iterated_derivative, hμ, iterated_pderiv_zero, map_zero]
      rwa [← hq, aeval_rename, Sum.elim_comp_inl] at this
    obtain ⟨eval_const_x, a, ha, eval_const_exists⟩ := exists_evalList_const zero_character_bounded_denominator
    obtain ⟨mirror_pair_fn, u, hu, hU', h0, h1⟩ := exists_spectral_decomp tail_in_u hqz (ℓ := eval_const_x) (by
      rw [eval_const_exists, aeval_C]
      simpa using ha)
    have h_log_height_nonneg_2 : iterated_pderiv_list mirror_pair_fn q ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at h1
      exact h1 rfl
    have hQb : main_estimates_and_descent b (iterated_pderiv_list mirror_pair_fn q) := integrality_degree_monotone_polynomial_homogenization_lift (by
      have := Nat.mul_le_mul_left g ((evalList_nonzero_length_le_totalDegree h_log_height_nonneg_2).trans hq_bound)
      omega) (iterated_derivative_height_bound_iterated_pderiv_height hqb hq_bound mirror_pair_fn)
    refine ⟨⟨S.γ, S.U.erase u, Function.update S.H u (iterated_pderiv_list mirror_pair_fn q), S.T, S.R⟩, c,
      ⟨hS.1.trans (by omega), fun i => ?_, fun i => integrality_degree_monotone_polynomial_homogenization_lift (by omega) (hS.2.2 i)⟩,
      ⟨erase_update h_extra_12.1 hu hU' h0 h1, h_extra_12.2⟩, fun j' => ⟨j', rfl⟩,
      Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hu⟩⟩
    by_cases hi : i = u
    · rw [hi]
      simpa using hQb
    · simpa [Function.update_of_ne hi] using integrality_degree_monotone_polynomial_homogenization_lift (by omega) (hS.2.1 i)
  ·
    obtain ⟨ℓ, a, ha, hℓ⟩ := exists_evalList_const hμ
    have h_not_in_torsion : ∀ l ∉ S.T,
        pderiv l (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 :=
      fun l hl => by rw [← aeval_commutes_pderiv, opaque_proposition_trivial_proof l hl, map_zero]
    have mu_property_x : aeval t (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 := by
      rw [aeval_aeval_compose_iterated_pderiv_height, h_valuation_power]
    have complex_sign_to_zmod2 : aeval t (iterated_pderiv_list ℓ
        (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F)) ≠ 0 := by
      rw [hℓ, aeval_C]
      exact ha
    obtain ⟨mirror_pair_fn, j, hj, hT', h0, h1⟩ := exists_spectral_decomp h_not_in_torsion mu_property_x complex_sign_to_zmod2
    rw [← aeval_commutes_iterated_derivative] at hT' h0 h1
    have r_nonneg : iterated_pderiv_list (mirror_pair_fn.map Sum.inr) K ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero, map_zero] at h1
      exact h1 rfl
    refine ⟨⟨S.γ, S.U, S.H, S.T.erase j, Function.update S.R j (iterated_pderiv_list (mirror_pair_fn.map Sum.inr) K)⟩,
      c, ⟨hS.1.trans (by omega), fun i => integrality_degree_monotone_polynomial_homogenization_lift (by omega) (hS.2.1 i), fun i => ?_⟩,
      ⟨h_extra_12.1, ?_⟩, fun j' => ⟨j', rfl⟩, Or.inl (Finset.card_erase_lt_of_mem hj)⟩
    · by_cases hi : i = j
      · rw [hi]
        simpa using integrality_degree_monotone_polynomial_homogenization_lift (by omega) (h_bounded_height _ r_nonneg)
      · simpa [Function.update_of_ne hi] using integrality_degree_monotone_polynomial_homogenization_lift (by omega) (hS.2.2 i)
    · have e : (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
            (Function.update S.R j (iterated_pderiv_list (mirror_pair_fn.map Sum.inr) K) i) : MvPolynomial σ F)) =
          Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
            (aeval (Sum.elim (fun k => C (c k)) X) (iterated_pderiv_list (mirror_pair_fn.map Sum.inr) K)) := by
        funext i
        by_cases hi : i = j
        · rw [hi, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      change jacobian_nondegeneracy_algebraic_independence_bounding (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
        (Function.update S.R j (iterated_pderiv_list (mirror_pair_fn.map Sum.inr) K) i) : MvPolynomial σ F)) t
      rw [e]
      exact erase_update h_extra_12.2 hj hT' h0 h1

private theorem schmidt_step_number_field {σ F : Type} [Fintype σ] [Field F] [NumberField F]
    (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F) (t : σ → F) {g b : ℕ}
    (hb : (g + 1) ^ g + g + 1 + (g + 1) * (g + 1) ≤ b) (hσ : Fintype.card σ ≤ g)
    (hS : S.bounded_complexity_framework g) (h_extra_12 : S.extended_graph_type c t) {r : ℝ} (hr : height_bound_exists_diophantine_approximation_framework_2 g r fun i : S.T => t i) :
    ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.bounded_complexity_framework b ∧ S'.extended_graph_type c' t ∧
      (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_property, polynomial_eval_result, h_coeff_degree_2⟩ := hr
  have hT : Fintype.card S.T ≤ g := (Fintype.card_coe S.T ▸ Finset.card_le_univ S.T).trans hσ
  have hcard : H.support.card ≤ (g + 1) ^ g :=
    (gheight_support_bound h_property).trans (Nat.pow_le_pow_right (by omega) hT)
  let c' : S.γ ⊕ H.support → F := Sum.elim c fun m => H.coeff m
  let P : MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ := ∑ m : H.support,
    X (Sum.inl (Sum.inr m)) * rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ))
  have hPdeg : P.totalDegree ≤ g + 1 := by
    refine totalDegree_finsetSum_le fun m _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans h_property
  have hPb : main_estimates_and_descent ((g + 1) ^ g + g + 1) P := by
    refine ⟨hPdeg.trans (by omega), (height_finset_sum_le_iterated_pderiv_height _ _).trans ?_⟩
    have h1 : ∀ m : H.support, sum_natAbs_coeffs (X (Sum.inl (Sum.inr m)) *
        rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ)) :
          MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ) = 1 := fun m => by
      rw [rename_monomial, X, monomial_mul_monomial, one_mul, height_monomial_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe]
    exact (hcard.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hPc : (aeval (Sum.elim (fun k => C (c' k)) X) P : MvPolynomial σ F) =
      rename Subtype.val H := by
    conv_rhs => rw [H.as_sum, map_sum, ← Finset.sum_coe_sort H.support]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, aeval_X, aeval_rename, ← aeval_monomial_rename]
    rfl
  have hμ0 : rename Subtype.val H ≠ 0 := fun h =>
    h_alg_indep_apply (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have mu_property_x : aeval t (rename Subtype.val H) = 0 := by
    rw [aeval_rename]
    exact h_coeff_degree_2
  have h_not_in_torsion : ∀ l ∉ S.T, pderiv l (rename Subtype.val H) = 0 := fun l hl =>
    pderiv_rename_zero_iterated_pderiv_height (f := (Subtype.val : S.T → σ)) (k := l)
      (fun s h => hl (h ▸ s.2)) H
  obtain ⟨ℓ, a, ha, hℓ⟩ := exists_evalList_const hμ0
  have complex_sign_to_zmod2 : aeval t (iterated_pderiv_list ℓ (rename Subtype.val H)) ≠ 0 := by
    rw [hℓ, aeval_C]
    exact ha
  obtain ⟨mirror_pair_fn, j, hj, hT', h0, h1⟩ := exists_spectral_decomp h_not_in_torsion mu_property_x complex_sign_to_zmod2
  rw [← hPc, ← aeval_commutes_iterated_derivative] at hT' h0 h1
  have r_nonneg : iterated_pderiv_list (mirror_pair_fn.map Sum.inr) P ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero, map_zero] at h1
    exact h1 rfl
  have hRb : main_estimates_and_descent b (iterated_pderiv_list (mirror_pair_fn.map Sum.inr) P) := integrality_degree_monotone_polynomial_homogenization_lift (by
    have := Nat.mul_le_mul_left (g + 1) ((evalList_nonzero_length_le_totalDegree r_nonneg).trans hPdeg)
    omega) (iterated_derivative_height_bound_iterated_pderiv_height hPb hPdeg _)
  have is_unit_preserved_under_ring_map : Function.Injective (Sum.map (Sum.inl : S.γ → S.γ ⊕ H.support) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  refine ⟨⟨S.γ ⊕ H.support, S.U.disjSum Finset.univ,
      Sum.elim (fun k => rename Sum.inl (S.H k)) fun _ => 0, S.T.erase j,
      Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
        (iterated_pderiv_list (mirror_pair_fn.map Sum.inr) P)⟩, c', ⟨?_, ?_, fun i => ?_⟩,
    ⟨disjSum_2 h_extra_12.1 _, ?_⟩, ?_, Finset.card_erase_lt_of_mem hj⟩
  · change Fintype.card (S.γ ⊕ H.support) ≤ b
    rw [Fintype.card_sum, Fintype.card_coe]
    have := hS.1
    omega
  · rintro (k | k)
    · exact (height_bounded_rename_iff Sum.inl_injective).2 (integrality_degree_monotone_polynomial_homogenization_lift (by omega) (hS.2.1 k))
    · exact content_zero_bounded b
  · by_cases hi : i = j
    · rw [hi]
      simpa using hRb
    · simpa [Function.update_of_ne hi] using
        (height_bounded_rename_iff is_unit_preserved_under_ring_map).2 (integrality_degree_monotone_polynomial_homogenization_lift (by omega) (hS.2.2 i))
  · have e : (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
          (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (iterated_pderiv_list (mirror_pair_fn.map Sum.inr) P) i) :
            MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
          (aeval (Sum.elim (fun k => C (c' k)) X) (iterated_pderiv_list (mirror_pair_fn.map Sum.inr) P)) := by
      funext i
      by_cases hi : i = j
      · rw [hi, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, aeval_rename, Sum.elim_comp_map]
        rfl
    change jacobian_nondegeneracy_algebraic_independence_bounding (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
      (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (iterated_pderiv_list (mirror_pair_fn.map Sum.inr) P) i) :
        MvPolynomial σ F)) t
    rw [e]
    exact erase_update h_extra_12.2 hj hT' h0 h1
  · rintro (k | m)
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (polynomial_eval_result m)

theorem lift_preserves_property_c_main : lift_preserves_jacobian_perturbation := by
  intro G G' hG g σ F _ _ _ S c t hσ hS h_extra_12
  have hb := lift_lower_bound_algebraic_independence_bounding hG g
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (g + 1) ^ g ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨fun hE => schmidt_step_field S c t (by nlinarith) hS h_extra_12 hE,
    fun r hr => schmidt_step_number_field S c t (by nlinarith) hσ hS h_extra_12 hr⟩

end bounded_height_framework.V.algebraic_independence_bounding
