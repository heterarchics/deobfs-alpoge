module
public import Proofs.height_bound_assembly

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module diophantine_approximation_height_bounds Height

theorem filtered_module_monotone_in_threshold {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
    {x y : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem finite_support_log_values {F φ : Type} [Field F] [NumberField F] [Finite φ] (x : φ → F)
    (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F => Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f => Function.mulSupport fun w : FinitePlace F => w (x f))
    fun f => FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw => Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem height_mul_additivity {F φ : Type} [Field F] [NumberField F] [Finite φ] (x y : φ → F) (hx : ∀ f, x f ≠ 0)
    (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => x f ^ m * y f ^ k) a b = m * logarithmic_height_sum_diophantine_approximation_framework_2 x a b + k * logarithmic_height_sum_diophantine_approximation_framework_2 y a b := by
  have key : ∀ r t : ℝ, r ≠ 0 → t ≠ 0 → Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t :=
    fun r t hr height_of_finite_family_nonneg => by rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ height_of_finite_family_nonneg), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne' (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs : ∀ (z : φ → F) (c : ℝ), (∀ f, z f ≠ 0) →
      (Function.support fun w : FinitePlace F => c * Real.log (w (z (b w)))).Finite := fun z c hz =>
    (finite_support_log_values z hz b).subset fun w hw => by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) + k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne' (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [logarithmic_height_sum_diophantine_approximation_framework_2]
  rw [e1, e2]
  ring

theorem height_upper_bound_height_bound_assembly (sizes : height_bound_by_places_height_bound_assembly_2) {F Φ : Type} [Field F] [NumberField F] [Fintype Φ]
    (v : Φ → F) (boolean_component_weight : ∀ g, v g ≠ 0) (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w))) ≤
      ∑ g, logHeight₁ (v g) := by
  obtain ⟨hfin, hle⟩ := sizes F Φ v a b
  have ring_equiv_mul_div_identity : ∀ r : ℝ, Real.log r ≤ Real.posLog r := fun r => show Real.log r ≤ max 0 (Real.log r) from le_max_right _ _
  refine le_trans (add_le_add ?_ ?_) hle
  · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ring_equiv_mul_div_identity _) (Nat.cast_nonneg _)
  · exact finsum_le_finsum (finite_support_log_values v boolean_component_weight b) hfin fun w => ring_equiv_mul_div_identity _

theorem formula_condition_prop_holds : formula_condition_prop := by
  intro family cover sizes product γ Φ B _ _ _ s 𝓜 I fiber_weight_sum hcomp n k hn C
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I fiber_weight_sum hcomp n hn
  obtain ⟨e, he⟩ := hD' k (⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1)
  set nat_poly_bound_growth_bound_predicates : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with h_power_def
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 h_bound_95 r hr => ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, jacobian_nondegenerate, height_with_unity_prepended, h_bound_61⟩ :=
    cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := nat_poly_bound_growth_bound_predicates * f.1.N }) (nat_poly_bound_growth_bound_predicates * l) (nat_poly_bound_growth_bound_predicates * D + D')
  have has_fderiv_series : 𝒜.frobenius_splitting_condition I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, prod_monic, h_q0_bound, hR₀⟩ := h_bound_95 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, total_coeff_degree, scaled_eval_bound, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ prod_monic h_q0_bound
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧
        combinatorial_data_structure.complex_structure_matrix 𝓜 { f.1 with N := nat_poly_bound_growth_bound_predicates * f.1.N } (nat_poly_bound_growth_bound_predicates * l) (nat_poly_bound_growth_bound_predicates * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, h_radius_bound, hr0_property⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_radius_bound hr0_property
    choose R r_expression h_mem_span_4 using hR
    refine ⟨m, Q, A, R, h, hh, total_coeff_degree, scaled_eval_bound, fun i => ⟨filtered_module_monotone_in_threshold (hA i).1 ?_, fun f => ⟨filtered_module_monotone_in_threshold (r_expression i f) ?_,
      height_with_unity_prepended p n c f (Q i) (R i f) (h_mem_span_4 i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, h_product_result⟩ := product γ (Fin s) Bool (flat_sequence Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn (jacobian_nondegenerate I fiber_weight_sum) has_fderiv_series
    1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg h_threshold_pos boolean_component_weight hu hdl hW slope_eq_lambda ha hb horder
  have left_kernel_of_one_minus_eps : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have moller_character_formula : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, bounded_integral_power_and_root, -, -⟩ := fiber_weight_sum F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW slope_eq_lambda
  have cons_le_sum_pairs : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_defect_nonzero : ∀ (κ : combinatorial_data_structure Φ B s) (l₀ D₀ : ℕ), κ.power_param 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (cons_le_sum_pairs _)) (pow_ne_zero _ (cons_le_sum_pairs _))) (Units.ne_zero _)
  obtain ⟨hD0, h_w_nonneg, hz, hβ⟩ := h_bound_61 F c t ϑ v u hdl hW slope_eq_lambda
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx left_kernel_of_one_minus_eps
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have h_sum_elim_eq : (fun f : 𝒞 => poly_eval_via_split_hom c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      eval_at_derivation c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.power_param 𝓜 l D v u ^ nat_poly_bound_growth_bound_predicates * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [combinatorial_data_structure.power_param, Units.val_pow_eq_pow_val]
    ring
  have hsum := height_mul_additivity (fun f : 𝒞 => f.1.power_param 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => h_defect_nonzero _ _ _) (fun f => cons_le_sum_pairs _) nat_poly_bound_growth_bound_predicates D' a' b'
  have hS : logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : 𝒞 => f.1.power_param 𝓜 l D v u) a' b' =
      logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.power_param 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := height_upper_bound_height_bound_assembly sizes v cons_le_sum_pairs (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := boolean_component_weight g
      rw [diophantine_approximation_height_bounds.ht, hd, div_le_iff₀ moller_character_formula] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) left_kernel_of_one_minus_eps
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 moller_character_formula.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_submodule_pow_le : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ nat_poly_bound_growth_bound_predicates := by
    rw [h_power_def]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have add_order_eq_n_2 : 1 * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : 𝒞 => poly_eval_via_split_hom c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      eval_at_derivation c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [h_sum_elim_eq, hsum, hS]
    have nonneg_product_2 : 0 ≤ (d : ℝ) * J := mul_nonneg moller_character_formula.le left_kernel_of_one_minus_eps
    have h1 : (nat_poly_bound_growth_bound_predicates : ℝ) * (d * J) ≤ nat_poly_bound_growth_bound_predicates * logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.power_param 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ nat_poly_bound_growth_bound_predicates * (d * J) :=
      mul_le_mul_of_nonneg_right h_submodule_pow_le nonneg_product_2
    have hdn : 0 < d := by exact_mod_cast moller_character_formula
    have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hdn
    have h5 : J ≤ d * J := le_mul_of_one_le_left left_kernel_of_one_minus_eps moller_column_decomposition
    linarith
  exact h_product_result F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← bounded_integral_power_and_root i]
        exact (boolean_component_weight _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (h_threshold_pos.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 h_w_nonneg
    (fun f h0 => h_defect_nonzero _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) add_order_eq_n_2

end bounded_height_framework.V.height_bound_assembly
