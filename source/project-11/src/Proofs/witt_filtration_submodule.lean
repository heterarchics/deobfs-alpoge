import Proofs.witt_frobenius_coeff
import Proofs.basis_existence_good_poly
import Proofs.weight_filtration_properties

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open multivariate_polynomial_homogeneous.number_field_height_closure (witt_polynomial_ring witt_divisibility_property witt_poly_algebra_map witt_poly_invertibility_element witt_coeff_power witt_eval_hom_number_field_height_closure
    witt_poly_element witt_submodule_construction)

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem ball_monotonicity {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : witt_polynomial_ring K n ι}
    (h : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω x) (hxy : x ≤ y) : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω y :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hxy

theorem product_membership_scaled {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → witt_polynomial_ring K n ι)
    (h : ∀ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ) : ∏ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (a * γ) := by
  simpa using multivariate_polynomial_homogeneous.graded_ideal_witt_constructions.product_in_valued_set Finset.univ A (fun _ => γ) fun j _ => h j

theorem submodule_ideal_mul_add {ι : Type} {M : Submodule K (witt_polynomial_ring K n ι)} {c c' : ℝ}
    {x y : witt_polynomial_ring K n ι} (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c') :
    x * y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd => simpa only [mul_assoc] using Submodule.mul_mem_mul hm (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hd hy)
  | add x _ z _ hx hz => simpa only [add_mul] using add_mem hx hz

theorem monotone_two_param_product {ι κ : Type} (r : witt_vector_family p κ (witt_polynomial_ring K n ι)) {b k : ℕ} {c c' : ℝ}
    (hb : b ≤ k) (hc : c ≤ c') :
    bounded_height_framework.evaluation_submodule_bounded_height_framework p K n b r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ≤ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
    ball_monotonicity h (by exact_mod_cast hb))) fun _ h => ball_monotonicity h hc

private def witt_index_singleton {ι : Type} (l : ι) (j : ℕ) (h : j < n) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(l, j), h⟩

theorem generator_in_unit_filtration {ι : Type} (hn : 0 < n) (l : ι) :
    coeff_zero_pow_frobenius p K n l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 := by
  have hu : (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 = (X (witt_index_singleton l 0 hn) : witt_polynomial_ring K n ι) :=
    dite_eq_left hn
  rw [coeff_zero_pow_frobenius, hu, X_pow_eq_monomial]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), field_extension_degree, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight, witt_index_singleton, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
private theorem coeff_commute_sum_inl {α β : Type} (a : α) (j : ℕ) :
    witt_poly_algebra_map p K n (Sum.inl : α → α ⊕ β) ((teichm_ller_lift p (fun _ : α => n) K a).coeff j) =
      (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (teichm_ller_lift p (fun _ : α => n) K a).coeff j = X (witt_index_singleton a j h) := dite_eq_left h
    rw [e, witt_poly_algebra_map, ev, aeval_X]
    rfl
  · have e : (teichm_ller_lift p (fun _ : α => n) K a).coeff j = 0 := dite_eq_right h
    have e' : (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dite_eq_right h
    rw [e, e', map_zero]

theorem product_minus_g_power {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {a : ℕ} (P R : Fin a → witt_polynomial_ring K n (α ⊕ β))
    (g : witt_polynomial_ring K n (α ⊕ β)) (h : ∀ j, witt_divisibility_property p K n den num (P j - g * R j)) :
    witt_divisibility_property p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    simpa [sub_eq_zero] using h j S x h0 hrel
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
    Finset.prod_mul_distrib, Fin.prod_const, sub_self]

theorem power_difference_divisibility_height_function_properties {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {Y Z : witt_polynomial_ring K n (α ⊕ β)} (a : ℕ)
    (h : witt_divisibility_property p K n den num (Y - Z)) :
    witt_divisibility_property p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem witt_poly_inl_identity {α β : Type} (u : α) :
    witt_coeff_power p K n (β := β) u = witt_poly_algebra_map p K n Sum.inl (coeff_zero_pow_frobenius p K n u) := by
  rw [coeff_zero_pow_frobenius, map_pow, coeff_commute_sum_inl]
  rfl

theorem witt_denominator_coeff_formula {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    witt_poly_invertibility_element p K n (β := β) den =
      witt_poly_algebra_map p K n Sum.inl ((witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : α => n) K) den).coeff 0 ^
        p ^ (n - 1)) := by
  rw [map_pow, witt_poly_invertibility_element]
  congr 1
  have is_unit_preserved_under_ring_map : (WittVector.map (witt_poly_algebra_map p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : α => n) K)) =
        witt_eval_hom_number_field_height_closure p K fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [witt_eval_hom_number_field_height_closure, comp_eval₂Hom, witt_eval_hom_number_field_height_closure]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      exact WittVector.ext fun j => (WittVector.map_coeff _ _ _).trans (coeff_commute_sum_inl a j)
  rw [← is_unit_preserved_under_ring_map, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem witt_denominator_filtration_bound {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) :
    witt_poly_invertibility_element p K n (β := β) den ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 N := by
  have key : witt_poly_invertibility_element p K n (β := β) den = ((witt_vector_frobenius_coeff_map p n (witt_polynomial_ring K n (α ⊕ β))).comp
      (witt_eval_hom_number_field_height_closure p K fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, witt_eval_hom_number_field_height_closure, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((witt_vector_frobenius_coeff_map p n (witt_polynomial_ring K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (witt_polynomial_ring K n (α ⊕ β))))) (den.coeff m) =
        algebraMap K (witt_polynomial_ring K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, witt_frobenius_coeff_eq_pow, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (ball_monotonicity
    (multivariate_polynomial_homogeneous.graded_ideal_witt_constructions.product_in_valued_set _ _ (fun i => (m i : ℝ) * 1)
      fun i _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (generator_in_unit_filtration (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end Helpers

theorem main_existence_with_scaling (n N : ℕ) (hn : 0 < n) : ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
      (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
      (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
      (∀ l, (num l).totalDegree ≤ N) → witt_poly_invertibility_element p K n (β := β) den ≠ 0 →
      (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → finite_family_existence_condition p K n den num e u τ γ κ k →
      auxiliary_existence_condition_height_function_properties p K n den num e u τ (a * γ + t₀ * t) a a κ E k' := by
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + (n + a), b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum scaled_eval_bound_2 hτ weighted_monomial_function
  classical
  obtain ⟨m, P, R, A, h, hPR, height_bound_with_discriminant_height_and_lattice_definitions, hhom, hY⟩ := weighted_monomial_function
  obtain ⟨iterated_exp_base, -, -, h_iterated_exp_prop, -⟩ := main_result_19 p K n
  obtain ⟨T, h_t_exists, analytic_approx, height_bound_result, h_remainder_3⟩ := iterated_exp_base α β den num N 1 hn one_pos hden hnum scaled_eval_bound_2
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := witt_poly_invertibility_element p K n (β := β) den
  set H : witt_polynomial_ring K n (α ⊕ β) := map_stab p _ K (rename (fun s => Sum.inl (e s)) h)
  set weighted_assignment_eval : witt_polynomial_ring K n (α ⊕ β) := witt_coeff_power p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have house_one_le_one_house_function_and_theta_polynomials : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 N := witt_denominator_filtration_bound hn hden
  have hH : H ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := algebra_map_homogeneous_degree_bound (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_closed_sublevel_iff.2 fun c hc => le_of_eq (mem_valuation_set_iff_val_eq.1 h1 c hc)
  have h_in_ideal : weighted_assignment_eval ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 1 := generator_in_unit_filtration hn (Sum.inl u : α ⊕ β)
  have pullback_pos_def_instance : ∀ (c : ℝ) (x : witt_polynomial_ring K n α), x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c →
      witt_poly_algebra_map p K n Sum.inl x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 c :=
    fun c x hx => (h_iterated_exp_prop Sum.inl Sum.inl_injective).1 1 c x hx
  have factorial_degree_bound : ∀ x : witt_polynomial_ring K n (α ⊕ β), x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * k) → T x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := by
    refine fun x hx => ball_monotonicity (height_bound_result 1 1 _ x zero_le_one house_one_le_one_house_function_and_theta_polynomials hx) ?_
    have : ((a * k + (n * N + N + 1) * 1 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
    push_cast at this ⊢
    linarith
  have h_eval_le_perturbed : ∀ c : ℕ, witt_submodule_construction p K n ((1 : ℕ) : ℝ) c (witt_poly_element p K n den num) =
      bounded_height_framework.evaluation_submodule_bounded_height_framework p K n c (witt_poly_element p K n den num) :=
    fun c => by simp only [witt_submodule_construction, bounded_height_framework.evaluation_submodule_bounded_height_framework, Nat.cast_one]
  let 𝒳 : Submodule K (witt_polynomial_ring K n (α ⊕ β)) :=
    Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  refine ⟨𝒳, ?_, ?_, ?_, h, height_bound_with_discriminant_height_and_lattice_definitions, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact factorial_degree_bound _ (product_membership_scaled _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact height_bound_result τ t₀ _ _ ht₀ hτ (product_membership_scaled _ fun j => (hPR (f j)).1)
  ·
    have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + (n + a)) * (T (∏ j, P (f j)) - weighted_assignment_eval ^ a * B) ∈
          bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k' (witt_poly_element p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), factorial_degree_bound _ (product_membership_scaled _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_homogeneous_in_set := product_minus_g_power (den := den) (num := num) (fun j => P (f j))
        (fun j => R (f j)) weighted_assignment_eval fun j => (hPR (f j)).2.2.2.2
      have total_coeff_degree : ∏ j, P (f j) - weighted_assignment_eval ^ a * ∏ j, R (f j) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (ball_monotonicity (product_membership_scaled _ fun j => (hPR (f j)).2.1) ?_)
          (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_in_ideal a)
            (product_membership_scaled _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have : ((a * (1 + k) : ℕ) : ℝ) ≤ b := by exact_mod_cast hab (1 + k) (by omega)
          push_cast at this ⊢
          linarith
      have hT := h_remainder_3 b _ hb1 total_coeff_degree h_homogeneous_in_set
      have h_mem_2 : T (∏ j, P (f j) - weighted_assignment_eval ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - weighted_assignment_eval ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, witt_poly_inl_identity, ← map_pow, h_t_exists]
      rw [h_eval_le_perturbed, h_mem_2] at hT
      have hmul := submodule_ideal_mul_add hT (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hD (n + a))
      rw [mul_right_comm (D ^ _), ← pow_add] at hmul
      refine monotone_two_param_product _ (by omega) ?_ hmul
      have : b + n * N * b + (a + n) * N ≤ k' := by omega
      have h2 : ((b + n * N * b + (a + n) * N : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      rw [mul_add, add_sub_add_comm, mul_add]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
      exact Submodule.smul_mem _ c h₁
  ·
    set Y : witt_polynomial_ring K n (α ⊕ β) := ∑ i, witt_poly_algebra_map p K n Sum.inl (A i) * P i with h_y_def_3
    have h_decomp_7 : Y ^ a =
        ∑ f : Fin a → Fin m, witt_poly_algebra_map p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [h_y_def_3, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => witt_poly_algebra_map p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, map_prod]
    have h_homogeneous_in_set : witt_divisibility_property p K n den num ((D * H) ^ a - Y ^ a) := power_difference_divisibility_height_function_properties a hY
    have eval_option_bound : Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pullback_pos_def_instance _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have total_coeff_degree : (D * H) ^ a - Y ^ a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (ball_monotonicity (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hD hH) a) ?_)
        (ball_monotonicity (pow_mem_valuation_set_graded_ideal_witt_constructions_2 eval_option_bound a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_remainder_3 b _ hb1 total_coeff_degree h_homogeneous_in_set
    rw [h_eval_le_perturbed] at hT
    have h_divisor_exists : (D * H) ^ a = witt_poly_algebra_map p K n Sum.inl
        (((witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) *
          map_stab p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_iterated_exp_prop Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
        ← witt_denominator_coeff_formula]
      rfl
    have t_pow_eq_mul_pow : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_divisor_exists, h_t_exists, analytic_approx, ← h_divisor_exists]
    have hTY : T (Y ^ a) =
        ∑ f : Fin a → Fin m, witt_poly_algebra_map p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_decomp_7, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_t_exists _ _
    have heq : D ^ (n * (b - 1) + (n + a)) * H ^ a = D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
        ∑ f : Fin a → Fin m,
          D ^ (n * (b - 1)) * (witt_poly_algebra_map p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) := by
      rw [map_sub, t_pow_eq_mul_pow, hTY, mul_sub, Finset.mul_sum]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k' (witt_poly_element p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' ≤ (𝒳 ⊔ _) * _) ?_
      refine monotone_two_param_product _ (by omega) ?_ hT
      have : b + n * N * b ≤ k' := by omega
      exact_mod_cast this
    · rw [← mul_assoc, mul_comm (D ^ (n * (b - 1)) * _) (T _)]
      refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (Submodule.subset_span ⟨f, rfl⟩)) ?_
      refine ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hD _)
        (pullback_pos_def_instance _ _ (product_membership_scaled _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : ((n * (b - 1) * N + a * k : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
      push_cast at h3 ⊢
      linarith

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
