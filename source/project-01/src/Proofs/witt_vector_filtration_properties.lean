module
public import Proofs.number_field_p_adic

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.number_field_p_adic_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule

namespace witt_vector_filtration_frobenius
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem filtered_module_monotone_in_threshold {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : local_chart_data_theta_series_lie_algebra K n ι} (h : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω x) (hxy : x ≤ y) :
    A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω y := mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hxy

theorem product_in_valuation_ring_witt_valuation_ring_filtration {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → local_chart_data_theta_series_lie_algebra K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (d i)) : ∏ i ∈ s, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact norm_set_mul (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem power_in_filtration_scaled {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → local_chart_data_theta_series_lie_algebra K n ι)
    (h : ∀ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ) : ∏ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (a * γ) := by
  have := product_in_valuation_ring_witt_valuation_ring_filtration Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem submodule_valuation_mul {ι : Type} {M : Submodule K (local_chart_data_theta_series_lie_algebra K n ι)} {c c' : ℝ} {x y : local_chart_data_theta_series_lie_algebra K n ι}
    (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c') : x * y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (norm_set_mul hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem witt_polynomial_filtration_monotone {ι κ : Type} (r : valuation_ring_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k) (hc : c ≤ c') :
    evaluation_submodule_bounded_height_framework p K n b r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ≤ evaluation_submodule_bounded_height_framework p K n k r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => filtered_module_monotone_in_threshold h (by exact_mod_cast hb)))
    fun _ h => filtered_module_monotone_in_threshold h hc

def embed_option_sigma {ι : Type} (l : ι) (j : ℕ) (h : j < n) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(l, j), h⟩

def witt_vector_coefficient_power (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : local_chart_data_theta_series_lie_algebra K n ι :=
  (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def frobenius_composed_with_coeff (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem frobenius_coeff_formula_witt_vector_filtration_frobenius {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    frobenius_composed_with_coeff p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem witt_vector_coeff_in_ideal {ι : Type} (hn : 0 < n) (l : ι) : witt_vector_coefficient_power p K n l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 = (X (embed_option_sigma l 0 hn) : local_chart_data_theta_series_lie_algebra K n ι) := dif_pos hn
  rw [witt_vector_coefficient_power, hu, X_pow_eq_monomial]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), degree_2, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [adjugate_times_eval, embed_option_sigma, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem pull_commutes_with_inl_coeff {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((teichm_ller_lift p (fun _ : α => n) K a).coeff j) =
      (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (teichm_ller_lift p (fun _ : α => n) K a).coeff j = X (embed_option_sigma a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (teichm_ller_lift p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem product_difference_divisibility {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) (g : local_chart_data_theta_series_lie_algebra K n (α ⊕ β))
    (h : ∀ j, witt_vanishing_criterion p K n den num (P j - g * R j)) :
    witt_vanishing_criterion p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj, Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem power_difference_divisibility_witt_vector_filtration_frobenius {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)} (a : ℕ) (h : witt_vanishing_criterion p K n den num (Y - Z)) :
    witt_vanishing_criterion p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem witt_map_eq_pull_inl {α β : Type} (u : α) :
    localized_power p K n (β := β) u = pull p K n Sum.inl (witt_vector_coefficient_power p K n u) := by
  rw [witt_vector_coefficient_power, map_pow, pull_commutes_with_inl_coeff]
  rfl

theorem norm_eq_coeff_zero_pow {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    witt_denominator_power p K n (β := β) den =
      pull p K n Sum.inl ((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, witt_denominator_power]
  congr 1
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : α => n) K)) = witt_eval_hom_witt_vector_polynomial_idioms p K fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [witt_eval_hom_witt_vector_polynomial_idioms, comp_eval₂Hom, witt_eval_hom_witt_vector_polynomial_idioms]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact pull_commutes_with_inl_coeff a j
  rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem norm_bounded_degree_in_ideal {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : witt_denominator_power p K n (β := β) den ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 N := by
  have key : witt_denominator_power p K n (β := β) den =
      ((frobenius_composed_with_coeff p n (local_chart_data_theta_series_lie_algebra K n (α ⊕ β))).comp (witt_eval_hom_witt_vector_polynomial_idioms p K fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, witt_eval_hom_witt_vector_polynomial_idioms, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((frobenius_composed_with_coeff p n (local_chart_data_theta_series_lie_algebra K n (α ⊕ β))).comp (WittVector.map (algebraMap K (local_chart_data_theta_series_lie_algebra K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, frobenius_coeff_formula_witt_vector_filtration_frobenius, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (filtered_module_monotone_in_threshold (product_in_valuation_ring_witt_valuation_ring_filtration _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_vector_coeff_in_ideal (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end witt_vector_filtration_frobenius

open witt_vector_filtration_frobenius in
theorem two_hypotheses_implication_main : two_hypotheses_implication := by
  intro iterated_exp_properties_hold n N hn
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + n + a, b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum scaled_eval_bound_2 hτ weighted_monomial_function
  classical
  obtain ⟨m, P, R, A, h, hPR, height_bound_with_discriminant_height_and_lattice_definitions, hhom, hY⟩ := weighted_monomial_function
  obtain ⟨iterated_exp_base, -, -, h_iterated_exp_prop, -⟩ := iterated_exp_properties_hold p K n
  obtain ⟨T, h_t_exists, analytic_approx_2, height_bound_result_2, h_remainder_6⟩ := iterated_exp_base α β den num N 1 hn one_pos hden hnum scaled_eval_bound_2
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := witt_denominator_power p K n (β := β) den with hd_def
  set H : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) := d_minus p _ K (rename (fun s => Sum.inl (e s)) h) with h_height_def
  set weighted_assignment_eval : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) := localized_power p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have house_one_le_one_house_function_and_theta_polynomials : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 N := norm_bounded_degree_in_ideal hn hden
  have hH : H ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := algebra_map_homogeneous_degree_bound (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_closed_sublevel_iff.2 fun c hc => le_of_eq (mem_valuation_set_iff_val_eq.1 h1 c hc)
  have h_in_ideal : weighted_assignment_eval ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 1 := witt_vector_coeff_in_ideal hn (Sum.inl u : α ⊕ β)
  have h_weight_graded_ideal : ∀ x : local_chart_data_theta_series_lie_algebra K n α, x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (h_iterated_exp_prop Sum.inl Sum.inl_injective).1 1 _ x hx
  have factorial_degree_bound : ∀ x : local_chart_data_theta_series_lie_algebra K n (α ⊕ β), x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * k) → T x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := fun x hx =>
    filtered_module_monotone_in_threshold (height_bound_result_2 1 1 _ x zero_le_one house_one_le_one_house_function_and_theta_polynomials hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have h_eval_le_perturbed : ∀ c : ℕ, perturbed_point p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = evaluation_submodule_bounded_height_framework p K n c (rel p K n den num) :=
    fun c => by simp only [perturbed_point, evaluation_submodule_bounded_height_framework, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, height_bound_with_discriminant_height_and_lattice_definitions, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact factorial_degree_bound _ (power_in_filtration_scaled _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact height_bound_result_2 τ t₀ _ _ ht₀ hτ (power_in_filtration_scaled _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - weighted_assignment_eval ^ a * B) ∈
          evaluation_submodule_bounded_height_framework p K n k' (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), factorial_degree_bound _ (power_in_filtration_scaled _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_homogeneous_in_set := product_difference_divisibility (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) weighted_assignment_eval
        fun j => (hPR (f j)).2.2.2.2
      have total_coeff_degree : ∏ j, P (f j) - weighted_assignment_eval ^ a * ∏ j, R (f j) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (filtered_module_monotone_in_threshold (power_in_filtration_scaled _ fun j => (hPR (f j)).2.1) ?_)
          (filtered_module_monotone_in_threshold (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_in_ideal a) (power_in_filtration_scaled _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := h_remainder_6 b _ hb1 total_coeff_degree h_homogeneous_in_set
      rw [h_eval_le_perturbed] at hT
      have h_mem_5 : T (∏ j, P (f j) - weighted_assignment_eval ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - weighted_assignment_eval ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, witt_map_eq_pull_inl, ← map_pow, h_t_exists]
      rw [h_mem_5] at hT
      have hmul := submodule_valuation_mul hT (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - weighted_assignment_eval ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - weighted_assignment_eval ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine witt_polynomial_filtration_monotone _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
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
      have e : D ^ (n * (b - 1) + n + a) * (x + y - weighted_assignment_eval ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - weighted_assignment_eval ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - weighted_assignment_eval ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - weighted_assignment_eval ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - weighted_assignment_eval ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with h_y_def_4
    have h_decomp_14 : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [h_y_def_4, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have h_homogeneous_in_set : witt_vanishing_criterion p K n den num ((D * H) ^ a - Y ^ a) := power_difference_divisibility_witt_vector_filtration_frobenius a hY
    have eval_option_bound : Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => norm_set_mul ((h_iterated_exp_prop Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have total_coeff_degree : (D * H) ^ a - Y ^ a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (filtered_module_monotone_in_threshold (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (norm_set_mul hD hH) a) ?_) (filtered_module_monotone_in_threshold (pow_mem_valuation_set_graded_ideal_witt_constructions_2 eval_option_bound a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_remainder_6 b _ hb1 total_coeff_degree h_homogeneous_in_set
    rw [h_eval_le_perturbed] at hT
    have h_divisor_exists_2 : (D * H) ^ a = pull p K n Sum.inl
        (((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * d_minus p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_iterated_exp_prop Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← norm_eq_coeff_zero_pow]
      rfl
    have t_pow_eq_mul_pow : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_divisor_exists_2, h_t_exists, analytic_approx_2, ← h_divisor_exists_2]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_decomp_14, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_t_exists _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, t_pow_eq_mul_pow, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        evaluation_submodule_bounded_height_framework p K n k' (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' ≤ (𝒳 ⊔ evaluation_submodule_bounded_height_framework p K n k' (rel p K n den num)) * _) ?_
      refine witt_polynomial_filtration_monotone _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine filtered_module_monotone_in_threshold (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hD _) (h_weight_graded_ideal _ (power_in_filtration_scaled _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

end bounded_height_framework_2.V.number_field_p_adic_transfer
