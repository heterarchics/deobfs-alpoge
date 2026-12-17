module

public import Proofs.witt_eval_approximation

public section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.height_bound_implications.is_fixed (witt_mv_polynomial pull hypotheses pullback_properties)

section degrees
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] {dep : L → ℕ} {ω : L → ℝ}

private theorem mem_ball_mono {g g' : ℝ} (h : g ≤ g') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem one_in_filtered_module_at_zero {g : ℝ} (hg : 0 ≤ g) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g := by
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (ω := ω) (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact mem_ball_mono hg h

private theorem submodule_mul_filtration {H : Submodule K (computable_with_exp_bound K dep)} {g : ℝ} (hg : 0 ≤ g) {x : computable_with_exp_bound K dep}
    (hx : x ∈ H) : x ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g := by
  simpa using Submodule.mul_mem_mul hx (one_in_filtered_module_at_zero (p := p) (ω := ω) hg)

private theorem submodule_ideal_ball_mono {H : Submodule K (computable_with_exp_bound K dep)} {g g' : ℝ} (h : g ≤ g') :
    H * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g ≤ H * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g' :=
  mul_le_mul' le_rfl (mem_ball_mono h)

private theorem flat_mul_mem_of_sum_le {H : Submodule K (computable_with_exp_bound K dep)} {x y : computable_with_exp_bound K dep} {g g' : ℝ}
    (hx : x ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g') :
    x * y ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (g + g') := by
  have h : H * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g' ≤ H * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (g + g') := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb => mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

private theorem product_in_valuation_ring_witt_valuation_ring_filtration {c : ℝ} :
    ∀ {m : ℕ} {a : Fin m → computable_with_exp_bound K dep}, (∀ i, a i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c) →
      ∏ i, a i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (m * c)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, Nat.cast_zero, zero_mul]
    exact one_in_filtered_module_at_zero le_rfl
  | m + 1, a, ha => by
    rw [Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ha 0) (product_in_valuation_ring_witt_valuation_ring_filtration fun i => ha i.succ)

private theorem product_difference_in_ideal {H : Submodule K (computable_with_exp_bound K dep)} {c : ℝ} :
    ∀ {m : ℕ} {a b : Fin m → computable_with_exp_bound K dep},
      (∀ i, a i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c ∧ b i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c ∧ a i - b i ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c) →
        ∏ i, a i - ∏ i, b i ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (m * c)
  | 0, _, _, _ => by simp
  | m + 1, a, b, h => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul]
    have key : a 0 * ∏ i : Fin m, a i.succ - b 0 * ∏ i : Fin m, b i.succ =
        (a 0 - b 0) * ∏ i : Fin m, a i.succ +
          (∏ i : Fin m, a i.succ - ∏ i : Fin m, b i.succ) * b 0 := by ring
    rw [key]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm]
      exact flat_mul_mem_of_sum_le (h 0).2.2 (product_in_valuation_ring_witt_valuation_ring_filtration fun i => (h i.succ).1)
    · exact flat_mul_mem_of_sum_le (product_difference_in_ideal fun i => h i.succ) (h 0).2.1

end degrees

section T_structure_bundle
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K]

omit [Fact p.Prime] in
private theorem ev_coeff_zero_eq {S : Type} [CommRing S] [Algebra K S] (z : tree_truncation_data p L S) (l : L) :
    ev K (fun _ : L => 2) z ((teichm_ller_lift p _ K l).coeff 0) = (z l).coeff 0 :=
  ev_X_eq_phi z ⟨(l, 0), two_pos⟩

omit [Fact p.Prime] in
private theorem map_X_coeff_formula (l : L) :
    map_stab p (fun _ : L => 2) K (X l) = (teichm_ller_lift p (fun _ : L => 2) K l).coeff 0 ^ p := by
  simp [map_stab]

private theorem coeff_zero_pow_support_eq_eval (ω : L → ℝ) (l : L) {a : grid_index_type fun _ : L => 2}
    (ha : a ∈ ((teichm_ller_lift p (fun _ : L => 2) K l).coeff 0 ^ p).support) : degree_2 p ω a = ω l := by
  obtain ⟨v, frame_derivative_formula⟩ : ∃ v : tree_node_tree_pullback_submodule (fun _ : L => 2), v = ⟨(l, 0), two_pos⟩ := ⟨_, rfl⟩
  have hu : (teichm_ller_lift p (fun _ : L => 2) K l).coeff 0 = X v := by
    subst frame_derivative_formula
    rfl
  rw [hu, X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold degree_2
  rw [Finsupp.weight_single, nsmul_eq_mul]
  subst frame_derivative_formula
  simp only [monomial_weight]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  field_simp
  ring

private theorem variable_in_valuation_ball (ω : L → ℝ) (l : L) :
    map_stab p (fun _ : L => 2) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (ω l) := by
  rw [map_X_coeff_formula]
  exact mem_closed_sublevel_iff.2 fun a ha => (coeff_zero_pow_support_eq_eval ω l ha).le

private theorem coeff_zero_pow_in_filtration {κ : Type} (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : L => 2)) (q : κ)
    {k : ℕ} (hk : 1 ≤ k) : (r q).coeff 0 ^ p ∈ evaluation_submodule_bounded_height_framework p K 2 k r := by
  have hle : (teichm_ller_lift p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k :=
    mem_closed_sublevel_iff.2 fun a ha => (coeff_zero_pow_support_eq_eval 1 q ha).trans_le
      (by rw [Pi.one_apply]; exact_mod_cast hk)
  have independent_on_Z : (teichm_ller_lift p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 :=
    mem_closed_superlevel_iff.2 fun a ha => (coeff_zero_pow_support_eq_eval 1 q ha).ge
  refine Submodule.mem_map.2 ⟨_, Submodule.mem_inf.2 ⟨independent_on_Z, hle⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_pow, ev_coeff_zero_eq]

private theorem witt_function_monotone_in_k {κ : Type} (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : L => 2)) {k k' : ℕ} (h : k ≤ k') :
    evaluation_submodule_bounded_height_framework p K 2 k r ≤ evaluation_submodule_bounded_height_framework p K 2 k' r :=
  Submodule.map_mono (inf_le_inf_left _ (mem_ball_mono (by exact_mod_cast h)))

variable [CharP K p]

private theorem integer_poly_in_filtration_by_degree (hCF : coeff_truncation_and_eval_property) (F : MvPolynomial L ℤ) :
    map_stab p (fun _ : L => 2) K (map (Int.castRingHom K) F) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 F.totalDegree := by
  obtain ⟨total_coeff_degree, scaled_eval_bound_2, -⟩ := hCF p K L F
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (total_coeff_degree F.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1 p
  rw [← scaled_eval_bound_2]
  change (def_witt_eval_poly p K F).coeff 0 ^ p ∈ _
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  convert h using 1
  field_simp

end T_structure_bundle

private theorem lift_growth_bound_ball_containment_transcendence_5 {G G' : ℕ → ℕ} (hL : bounded_height_framework.V.algebraic_independence_bounding.Lift G G') (g : ℕ) :
    g * (g * (1 + g) + g + g + 1) + g + 1 ≤ G' g := by
  have fiber_product_construction : id ≤ G := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have house_pow_le_pow_house : g + 1 ≤ (g + 2) ^ g :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) g)
  calc g * (g * (1 + g) + g + g + 1) + g + 1 ≤ (g + 1) * (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_right _ house_pow_le_pow_house
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le fiber_product_construction 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

section iterate_state
variable {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem submodule_product_membership_ball_containment_transcendence {Q : Type} {dep : Q → ℕ} {H : Submodule K (computable_with_exp_bound K dep)}
    {a e k pi_form_sum : ℕ} {gaussian_summability_and_fourier_approximation main_bounded_result valuation_ratio_condition_valuation_dependent_determinant U exp_to_GL Y B : computable_with_exp_bound K dep}
    (h_q_2 : gaussian_summability_and_fourier_approximation ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (h_pos_im : main_bounded_result ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hxu : exp_to_GL ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (h_sigma_eval_sub : valuation_ratio_condition_valuation_dependent_determinant ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 pi_form_sum) (hY : Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k) (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k)
    (h₀ : gaussian_summability_and_fourier_approximation - main_bounded_result * valuation_ratio_condition_valuation_dependent_determinant ∈ H) (h₁ : U - exp_to_GL ^ a * gaussian_summability_and_fourier_approximation ^ e ∈ H)
    (hK : valuation_ratio_condition_valuation_dependent_determinant ^ e * (Y - exp_to_GL ^ a * B) ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k) :
    gaussian_summability_and_fourier_approximation ^ e * Y - U * B ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (e * (1 + pi_form_sum) + a + k + 1) := by
  have hc : (0 : ℝ) ≤ 1 + pi_form_sum := by positivity
  have hE : (e : ℝ) ≤ e * (1 + pi_form_sum) := by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
    (Nat.cast_nonneg pi_form_sum : (0 : ℝ) ≤ pi_form_sum)]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have house_pow_le_pow_house : gaussian_summability_and_fourier_approximation ^ e - (main_bounded_result * valuation_ratio_condition_valuation_dependent_determinant) ^ e ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (e * (1 + pi_form_sum)) := by
    have h := product_difference_in_ideal (m := e) (a := fun _ => gaussian_summability_and_fourier_approximation) (b := fun _ => main_bounded_result * valuation_ratio_condition_valuation_dependent_determinant) fun _ =>
      ⟨mem_ball_mono (by linarith [(Nat.cast_nonneg pi_form_sum : (0 : ℝ) ≤ pi_form_sum)]) h_q_2, mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_pos_im h_sigma_eval_sub,
        submodule_mul_filtration hc h₀⟩
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hdiff : Y - exp_to_GL ^ a * B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (a + k) := by
    refine Submodule.sub_mem _ (mem_ball_mono (by linarith) hY) ?_
    simpa using mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hxu a) hB
  have key : gaussian_summability_and_fourier_approximation ^ e * Y - U * B = (gaussian_summability_and_fourier_approximation ^ e - (main_bounded_result * valuation_ratio_condition_valuation_dependent_determinant) ^ e) * (Y - exp_to_GL ^ a * B) +
      valuation_ratio_condition_valuation_dependent_determinant ^ e * (Y - exp_to_GL ^ a * B) * main_bounded_result ^ e - (U - exp_to_GL ^ a * gaussian_summability_and_fourier_approximation ^ e) * B := by ring
  rw [key]
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact submodule_ideal_ball_mono (by linarith) (flat_mul_mem_of_sum_le house_pow_le_pow_house hdiff)
  · exact submodule_ideal_ball_mono (by linarith) (flat_mul_mem_of_sum_le hK (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_pos_im e))
  · exact submodule_ideal_ball_mono (by linarith) (flat_mul_mem_of_sum_le (submodule_mul_filtration le_rfl h₁) hB)

variable [CharP K p]

private theorem map_filtration_bound [Finite ι] (hCF : coeff_truncation_and_eval_property) (h_intro_var_48 : pullback_properties p K 2)
    {Q κ' : Type} [Finite Q] {ρ : κ → MvPolynomial ι ℤ} {f : ι → Q} (hf : Function.Injective f)
    {f' : κ → κ'} (hf' : Function.Injective f') (r' : tree_truncation_data p κ' (witt_mv_polynomial K 2 Q))
    (hr' : ∀ b, r' (f' b) = aeval (fun l => teichm_ller_lift p _ K (f l)) (ρ b)) (k : ℕ) :
    (def_shifted_submodule p K ρ k).map (pull p K 2 f).toLinearMap ≤ evaluation_submodule_bounded_height_framework p K 2 k r' * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite Q
  rw [def_shifted_submodule, Submodule.map_mul]
  refine mul_le_mul' ((h_intro_var_48 f hf).2.2.2.2 f' _ r' k hf' fun b j hj => ?_)
    (Submodule.map_le_iff_le_comap.2 fun A hA => (h_intro_var_48 f hf).1 1 k A hA)
  rw [WittVector.map_coeff, hr']
  exact (hCF p K ι (ρ b)).2.2 _ (fun l => teichm_ller_lift p _ K (f l)) j hj

private theorem coeff_zero_eq_renamed_polynomial (hCF : coeff_truncation_and_eval_property) {d : ℕ} {ρ : κ → MvPolynomial ι ℤ}
    {E : MvPolynomial ι ℤ} {u : ι} {a e : ℕ}
    (r' : tree_truncation_data p ((κ ⊕ Fin 2) × Fin d) (witt_mv_polynomial K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => teichm_ller_lift p _ K (l, q.2)) (witt_vector_system_def ρ E u a e q.1))
    (q : κ ⊕ Fin 2) (i : Fin d) :
    (r' (q, i)).coeff 0 ^ p =
      map_stab p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (witt_vector_system_def ρ E u a e q))) := by
  rw [hr', show (fun l => teichm_ller_lift p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, i)) =
    teichm_ller_lift p _ K ∘ fun l => (l, i) from rfl, ← aeval_rename]
  exact (hCF p K _ _).2.1

private theorem pulled_back_element_in_filtration [Finite ι] (hCF : coeff_truncation_and_eval_property) (h_intro_var_48 : pullback_properties p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : tree_truncation_data p ((κ ⊕ Fin 2) × Fin d) (witt_mv_polynomial K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => teichm_ller_lift p _ K (l, q.2)) (witt_vector_system_def ρ E u a e q.1))
    (hk : k + 1 ≤ k') (i : Fin d) {Y B : witt_mv_polynomial K 2 ι}
    (hY : Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k)
    (hK : def_witt_coeff_power p K E ^ e * (Y - def_witt_coeff_power p K (X u) ^ a * B) ∈ def_shifted_submodule p K ρ k) :
    map_stab p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) Y -
             map_stab p _ K (X (.inr 2, i)) * pull p K 2 (fun l => (.inl l, i)) B ∈
      evaluation_submodule_bounded_height_framework p K 2 k' r' * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (e * (1 + E.totalDegree) + a + k + 1) := by
  have := Fintype.ofFinite ι
  set f : ι → (ι ⊕ Fin 3) × Fin d := fun l => (.inl l, i) with h_def_f
  have hf : Function.Injective f := fun l l' h => Sum.inl_injective (congrArg Prod.fst h)
  have hP := h_intro_var_48 f hf
  have h_sigma_eval_sub : pull p K 2 f (map_stab p _ K (map (Int.castRingHom K) E)) =
      map_stab p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (rename Sum.inl E))) := by
    rw [hP.2.2.2.1, rename_rename, map_rename]
    rfl
  have hxu : pull p K 2 f (map_stab p _ K (X u)) = map_stab p _ K (X (.inl u, i)) := by
    rw [hP.2.2.2.1, rename_X]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ l, map_stab p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 :=
    fun l => variable_in_valuation_ball 1 l
  have from_membership : 1 ≤ k' := by omega
  rw [(hCF p K ι E).2.1, (hCF p K ι (X u)).2.1, map_X] at hK
  refine submodule_product_membership_ball_containment_transcendence (house_one_le_one_house_function_and_theta_polynomials _) (house_one_le_one_house_function_and_theta_polynomials (.inr 0, i)) (hxu ▸ house_one_le_one_house_function_and_theta_polynomials _)
    (hP.1 1 _ _ (integer_poly_in_filtration_by_degree hCF E)) (hP.1 1 _ _ hY) (hP.1 1 _ _ hB) ?_ ?_ ?_
  · rw [h_sigma_eval_sub]
    convert coeff_zero_pow_in_filtration r' (.inr 0, i) from_membership using 1
    rw [coeff_zero_eq_renamed_polynomial hCF r' hr']
    simp [witt_vector_system_def]
  · rw [hxu]
    convert coeff_zero_pow_in_filtration r' (.inr 1, i) from_membership using 1
    rw [coeff_zero_eq_renamed_polynomial hCF r' hr']
    simp [witt_vector_system_def]
  · have h := map_filtration_bound hCF h_intro_var_48 hf (f' := fun b => (.inl b, i))
      (fun b b' h => Sum.inl_injective (congrArg Prod.fst h)) r'
      (fun b => by rw [hr']; exact aeval_rename _ _ _) k (Submodule.mem_map_of_mem hK)
    simp only [AlgHom.toLinearMap_apply, map_mul, map_pow, map_sub] at h
    exact mul_le_mul' (witt_function_monotone_in_k r' (by omega)) le_rfl h

end iterate_state

section product
variable {ι κ : Type} [Finite ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem product_in_filtration_intersection (hCF : coeff_truncation_and_eval_property) (h_intro_var_48 : pullback_properties p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : tree_truncation_data p ((κ ⊕ Fin 2) × Fin d) (witt_mv_polynomial K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => teichm_ller_lift p _ K (l, q.2)) (witt_vector_system_def ρ E u a e q.1))
    (hk' : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k')
    (τ : ι ⊕ Fin 3 → ℝ) (γ' γ₀ : ℝ) (Y B : Fin d → witt_mv_polynomial K 2 ι)
    (h_y_b : ∀ i, Y i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (τ ∘ .inl) γ' ∧ Y i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ B i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
      def_witt_coeff_power p K E ^ e * (Y i - def_witt_coeff_power p K (X u) ^ a * B i) ∈ def_shifted_submodule p K ρ k)
    (hγ : d * (γ' + e * τ (.inr 1)) ≤ γ₀) :
    ∏ i, map_stab p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) γ₀ ⊓
        (Submodule.span K {(∏ i, map_stab p _ K (X (.inr 2, i))) ^ 1} ⊔ evaluation_submodule_bounded_height_framework p K 2 k' r') *
          weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := by
  have := Fintype.ofFinite ι
  set f : Fin d → ι → (ι ⊕ Fin 3) × Fin d := fun i l => (.inl l, i) with h_def_f
  have hf : ∀ i, Function.Injective (f i) :=
    fun i l l' h => Sum.inl_injective (congrArg Prod.fst h)
  set c : ℝ := e * (1 + E.totalDegree) + a + k + 1 with hc
  have hk'' : (d : ℝ) * c + k + 1 ≤ k' := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    push_cast at h
    linarith
  have he1 : (e : ℝ) ≤ e * (1 + E.totalDegree) := by
    nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
      (Nat.cast_nonneg E.totalDegree : (0 : ℝ) ≤ E.totalDegree)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have house_one_le_one_house_function_and_theta_polynomials : ∀ l, map_stab p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 :=
    fun l => variable_in_valuation_ball 1 l
  have hY' : ∀ i, pull p K 2 (f i) (Y i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k :=
    fun i => (h_intro_var_48 _ (hf i)).1 1 _ _ (h_y_b i).2.1
  have hB' : ∀ i, pull p K 2 (f i) (B i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k :=
    fun i => (h_intro_var_48 _ (hf i)).1 1 _ _ (h_y_b i).2.2.1
  have hA : ∀ i, map_stab p _ K (X (.inr 1, i)) ^ e * pull p K 2 (f i) (Y i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c :=
    fun i => mem_ball_mono (g := e + k) (by linarith)
      (by simpa using mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (house_one_le_one_house_function_and_theta_polynomials (.inr 1, i)) e) (hY' i))
  have h_extra_bound_4 : ∀ i, map_stab p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c :=
    fun i => mem_ball_mono (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (house_one_le_one_house_function_and_theta_polynomials _) (hB' i))
  have hdiff := product_difference_in_ideal (H := evaluation_submodule_bounded_height_framework p K 2 k' r') fun i => ⟨hA i, h_extra_bound_4 i,
    pulled_back_element_in_filtration hCF h_intro_var_48 r' hr' (by omega) i (h_y_b i).2.1 (h_y_b i).2.2.1 (h_y_b i).2.2.2⟩
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact mem_ball_mono (by nlinarith) (product_in_valuation_ring_witt_valuation_ring_filtration hA)
  · have h_third_component_6 : ∀ i, (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) ∘ f i = τ ∘ Sum.inl := fun _ => rfl
    have h := product_in_valuation_ring_witt_valuation_ring_filtration (c := e * τ (.inr 1) + γ') fun i =>
      mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_valuation_ball (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) (.inr 1, i)) e)
        ((h_intro_var_48 _ (hf i)).1 (fun q => τ q.1) _ _ ((h_third_component_6 i).symm ▸ (h_y_b i).1))
    exact mem_ball_mono (by linarith) h
  · have h₁ : ∏ i, map_stab p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈
        (Submodule.span K {(∏ i, map_stab p _ K (X (.inr 2, i))) ^ 1} ⊔ evaluation_submodule_bounded_height_framework p K 2 k' r') *
          weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := by
      rw [Finset.prod_mul_distrib]
      have hle : Submodule.span K {(∏ i, map_stab p _ K (X (.inr 2, i))) ^ 1} *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K 1 (d * k) ≤
          (Submodule.span K {(∏ i, map_stab p _ K (X (.inr 2, i))) ^ 1} ⊔ evaluation_submodule_bounded_height_framework p K 2 k' r') *
            weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' :=
        mul_le_mul' le_sup_left (mem_ball_mono (by nlinarith))
      exact hle (Submodule.mul_mem_mul (by rw [pow_one]; exact Submodule.mem_span_singleton_self _)
        (product_in_valuation_ring_witt_valuation_ring_filtration hB'))
    have h₂ := mul_le_mul' (le_sup_right (a := Submodule.span K
      {(∏ i, map_stab p _ K (X (.inr 2, i))) ^ 1})) (mem_ball_mono (g' := (k' : ℝ)) (by nlinarith)) hdiff
    convert Submodule.add_mem _ h₁ h₂ using 1
    ring

end product

theorem lift_implies_target_property_ball_containment_transcendence_2 : lift_implies_target_property_ball_containment_transcendence_3 := by
  intro hT hCF G G' hL ι κ _ _ ρ E u d a e k g hg hE k' hk' p _ K _ _ τ γ' γ Y B h_y_b hγ
  have h_intro_var_48 : pullback_properties p K 2 := (hT p K 2).2.2.2.1
  have hsize : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k' := by
    refine le_trans ?_ ((lift_growth_bound_ball_containment_transcendence_5 hL g).trans hk')
    gcongr <;> omega
  simp only [bounded_height_framework.null, bot_sup_eq, sup_bot_eq, iInf_const]
  exact product_in_filtration_intersection hCF h_intro_var_48 _ (fun _ => rfl) hsize τ γ' (γ 0) Y B h_y_b hγ

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
