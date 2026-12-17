module
public import Proofs.height_valuation_lift_bounds
public import Proofs.absval_log_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data Finset
open valuation_height_bounds_4.heights_valuations_kahler.absval_log_bounds

def height_bound_constant_heights_valuations_kahler (height_bound_exponent_core_height_inequality I : ℕ) : ℝ := 100 * (1 + I * 2 ^ I) * (height_bound_exponent_core_height_inequality + 1)

set_option maxHeartbeats 4000000 in
open Classical bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2 in
theorem auxiliary_height_bound_main_heights_valuations_kahler (hpf : product_formula_element) (h_log_factorial_bound : product_formula_natural_number) (h_ratio_in_oval : normalized_surplus_bounds)
    (eventually_near_zero_2 : max_zero_difference_bound) (weighted_sum_ineq : weighted_sum_inequality_2) (lattice_hom_data : nonarchimedean_determinant_bound_derivation_height_bounds) (deriv_bound_exists : derivation_height_bound_existence)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K} {M : Type} [Fintype M]
    [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M) (o : M) (a₀ a₁ : 𝓑.witt_polynomial_data_index_type) (k : ℕ)
    (ho : o ∉ Set.range j) (z : valuation_data_diophantine_approximation_framework_2 P.L F) (S Sc s_prime : Finset F) (Ξ h_dense_subspace h_choice_fn : M → Finset P.L) (finset_k finite_subset_k0 : Finset K)
    (c : 𝓑.witt_polynomial_data_index_type → F) (h : M → P.L) (m : 𝓑.witt_polynomial_data_index_type → ℕ) (e : 𝓑.witt_polynomial_data_index_type → 𝓑.witt_polynomial_data_index_type → ℕ) (r N : ℕ) (E Hc : ℝ)
    (hconst : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c)
    (hc : ∀ i, ∀ u ∈ h_choice_fn i, u ∈ Ξ i ∧ u ∈ h_dense_subspace i)
    (boolean_component_weight : ∀ i, ∀ f ∈ finset_k, P.x (.inr i) f ∈ Ξ i ∧ P.x (.inr i) f ∈ h_dense_subspace i)
    (h0 : ∀ i, ∀ f ∈ finite_subset_k0, P.x (.inr i) f ∈ Ξ i)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_dense_subspace i)
    (log_height_rational_bound : ∀ i ∉ insert o (Set.range j), ratio_def P j o a₀ a₁ i ∈ Ξ i)
    (weighted_monomial_function : ∀ i, ∀ u ∈ Ξ i ∪ h_dense_subspace i, z.val u ≠ 0 ∧ z.val (P.pd (.inr i) u) ≠ 0)
    (discrete_gaussian_lattice : ∀ i a, one_point_coords P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A)
    (hdc : ∀ a b, matrix_entry_inverse P j a b ∈ z.A)
    (h_forall_k_j : ∀ a, ∀ i ∉ Set.range j, z.val (matrix_vector_product_heights_valuations_kahler P j a i) ≠ 0)
    (hh : ∀ i, z.val (h i) ≠ 0)
    (group_action_jet_smoothness : ∀ i ∉ insert o (Set.range j), z.val (ratio_mod_p P j o a₀ a₁ i) ≠ 0)
    (coeff_nonzero_bound : ∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type * m a) (hr : 0 < r) (hN : 0 < N)
    (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (h_contradiction_2 : (N : F) ∈ S)
    (h_nonempty : finset_k.Nonempty) (h_sc_subset : Sc ⊆ S) (h_height_bound_8 : ∀ s ∈ Sc ∪ s_prime, ht s ≤ Hc) (h_continuous_on : 0 ≤ Hc)
    (hcov : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ finset_k, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (one_point_coords P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (one_point_coords P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (one_point_coords P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3)
    (h_place_condition : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ), (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) →
      (∀ i, 0 < μ i) →
      (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ Sc, w s ≤ ν) → (∀ s ∈ s_prime, w s ≤ ν) → (∀ i, ∀ u ∈ h_choice_fn i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤
          max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
        ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
          w (c a * z.val (matrix_vector_product_heights_valuations_kahler P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
            ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
      (IsNonarchimedean w → (∀ s ∈ Sc, w s ≤ 1) → w (N : F) = 1 →
        (∀ i a, w (z.val (one_point_coords P (.inr i) a)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (matrix_entry_inverse P j a b) ^ m a) ≤
          ∏ b', μ (j b') ^ e a b'))
    (hE : 0 ≤ E)
    (hsF : choice_admissibility (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E)
    (hsB : choice_admissibility (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) h_dense_subspace E) :
    (∀ i, choice_admissibility (fun _ : Unit => P.pd (.inr i)) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩)
      (fun _ => finite_subset_k0.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
        (E + Fintype.card M * ((Sc.card + s_prime.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
    ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      (∀ a, ht (z.val (ratio_def P j o a₀ a i)) ≤ height_bound_constant_heights_valuations_kahler (Fintype.card M) (Fintype.card 𝓑.witt_polynomial_data_index_type) *
        (E + ((Sc.card + s_prime.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
      ht (z.val (ratio_mod_p P j o a₀ a₁ i) / z.val (ratio_mod_p P j o a₀ a₁ i')) ≤
        height_bound_constant_heights_valuations_kahler (Fintype.card M) (Fintype.card 𝓑.witt_polynomial_data_index_type) * (E + ((Sc.card + s_prime.card) * Hc / (k + 1) + 2 * Real.log N)) := by
  classical
  open bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.valuation_ring_finite_places bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.slack_variable_bounds
    bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.pairing_determinant_cross_ratio in
  set S' : Finset P.L := S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩ with hS'
  have h_val_nonzero_in_set : ∀ {u : P.L}, z.val u ≠ 0 → u ∈ z.A := fun {u} hu => by
    by_contra hA; exact hu (val_of_not_mem_eq_zero z hA)
  have inv_in_a : ∀ {u : P.L}, z.val u ≠ 0 → u⁻¹ ∈ z.A := fun {u} hu => hinv u (h_val_nonzero_in_set hu) hu
  have hnez : ∀ {u : P.L}, z.val u ≠ 0 → u ≠ 0 := fun {u} hu h0 => hu (by rw [h0, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations])
  have sign_to_zmod2 : ∀ w : FinitePlace F, (∀ c' ∈ S', w (z.val c') = 1) ↔ ∀ s ∈ S, w s = 1 := by
    intro w
    constructor
    · intro hw s hs
      have := hw _ (Finset.mem_map_of_mem _ hs)
      rwa [Function.Embedding.coeFn_mk, (hconst s).2] at this
    · intro hw c' hc'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hc'
      rw [Function.Embedding.coeFn_mk, (hconst s).2]
      exact hw s hs
  have hfA : ∀ i, ∀ u ∈ Ξ i ∪ h_dense_subspace i, (u ∈ z.A ∧ u⁻¹ ∈ z.A) ∧ (P.pd (.inr i) u ∈ z.A ∧ (P.pd (.inr i) u)⁻¹ ∈ z.A) :=
    fun i u hu => ⟨⟨h_val_nonzero_in_set (weighted_monomial_function i u hu).1, inv_in_a (weighted_monomial_function i u hu).1⟩,
      ⟨h_val_nonzero_in_set (weighted_monomial_function i u hu).2, inv_in_a (weighted_monomial_function i u hu).2⟩⟩
  have h_valuation_derivation : ∀ i, ∀ u ∈ Ξ i ∪ h_dense_subspace i,
      z.val (P.pd (.inr i) u / u) = z.val (P.pd (.inr i) u) / z.val u := fun i u hu =>
    valuation_map_div z (hfA i u hu).2.1 (hfA i u hu).1.1 (hfA i u hu).1.2
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, ∀ u ∈ Ξ i ∪ h_dense_subspace i, z.val (P.pd (.inr i) u / u) ≠ 0 := fun i u hu => by
    rw [h_valuation_derivation i u hu]; exact div_ne_zero (weighted_monomial_function i u hu).2 (weighted_monomial_function i u hu).1
  have hxv : ∀ i, ∀ u ∈ finset_k, P.x (.inr i) u ∈ Ξ i ∧ P.x (.inr i) u ∈ h_dense_subspace i := boolean_component_weight
  have h_exists_unit : ∀ i (w : FinitePlace F), (∀ c' ∈ S', w (z.val c') = 1) → ∃ u ∈ finset_k,
      w (z.val (P.x (.inr i) u)) = 1 ∧ (∀ a, w (z.val (one_point_coords P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u)))) ∧
      ∀ a b, w (z.val (one_point_coords P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (one_point_coords P (.inr i) b)) ≤
          w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := fun i w hw => by
    obtain ⟨u, hu, h1, h2⟩ := hcov i w ((sign_to_zmod2 w).1 hw)
    obtain ⟨a₂⟩ : Nonempty 𝓑.witt_polynomial_data_index_type := ⟨a₀⟩
    exact ⟨u, hu, h1, fun a => (h2 a a₂).1, fun a b => (h2 a b).2⟩
  obtain ⟨u₀, h_u0_le_u⟩ := h_nonempty
  obtain ⟨h_main_obtain_2, h_diag_component, mu_nonzero, h_fourth_obtained, h_last_witness, h_last_component_3, h_seventh_component, -, hEF⟩ := deriv_bound_exists F P.L F M (P.pd ∘ Sum.inr) z S' Ξ E
    (fun i => ⟨_, (hxv i u₀ h_u0_le_u).1⟩) (fun i u hu => house_zero_eq_zero_house_function_and_theta_polynomials i u (Finset.mem_union_left _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := h_exists_unit i w hw
      exact ⟨_, (hxv i u hu).1, h1⟩) hsF
  obtain ⟨μB, h_measure_prop, hμB, h_measure_2, pd_composition, h_mu_b, h_sieve_cond, -, hb_applied⟩ := deriv_bound_exists F P.L F M (P.pd ∘ Sum.inr) z S' h_dense_subspace E
    (fun i => ⟨_, (hxv i u₀ h_u0_le_u).2⟩) (fun i u hu => house_zero_eq_zero_house_function_and_theta_polynomials i u (Finset.mem_union_right _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := h_exists_unit i w hw
      exact ⟨_, (hxv i u hu).2, h1⟩) hsB
  set X : Finset F := (Finset.univ.biUnion fun i : M =>
      ((Ξ i ∪ h_dense_subspace i).image fun u => z.val (P.pd (.inr i) u / u)) ∪
      ({z.val (h i), z.val (ratio_mod_p P j o a₀ a₁ i)} ∪
      ((Finset.univ.image fun a => z.val (matrix_vector_product_heights_valuations_kahler P j a i)) ∪
      (Finset.univ.image fun a => z.val (ratio_def P j o a₀ a i))))) ∪
      ((Sc ∪ s_prime) ∪ insert (N : F) (Finset.univ.image c)) with h_ratio_quantity_eq
  have bounded_height_bound : ∀ i, ∀ u ∈ Ξ i ∪ h_dense_subspace i, z.val (P.pd (.inr i) u / u) ∈ X := fun i u hu =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)⟩)
  have h_pow_bound_9 : ∀ i (y : F), (y = z.val (h i) ∨ y = z.val (ratio_mod_p P j o a₀ a₁ i) ∨
      (∃ a, y = z.val (matrix_vector_product_heights_valuations_kahler P j a i)) ∨ ∃ a, y = z.val (ratio_def P j o a₀ a i)) → y ∈ X := by
    intro i y hy
    refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩)
    rcases hy with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hXs : ∀ s ∈ Sc ∪ s_prime, s ∈ X := fun s hs => Finset.mem_union_right _ (Finset.mem_union_left _ hs)
  have h_exp_decay_bound : (N : F) ∈ X := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have h_analytic_at_2 : ∀ a, c a ∈ X := fun a => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  obtain ⟨T, mul_support_subset, hTν⟩ := finite_place_support_finite_set hpf X (Sum.elim h_diag_component h_measure_prop)
    (fun s => by cases s with | inl i => exact h_last_witness i | inr i => exact pd_composition i)
  have h_moller_condition : ∀ y ∈ X, ∀ w : FinitePlace F, Real.log (w y) ≠ 0 → w ∈ T := fun y hy w hw => by
    by_cases h0 : y = 0
    · rw [h0, map_zero, Real.log_zero] at hw; exact absurd rfl hw
    · exact mul_support_subset y hy h0 w hw
  have valuation_log_sum_zero : ∀ y ∈ X, y ≠ 0 → ∑ p : theory_with_continuous_lub T, p.action_2 * Real.log (p.place_type_to_absolute_value y) = 0 :=
    fun y hy h0 => log_product_formula_valuation_ring_finite_places hpf T h0 (h_moller_condition y hy)
  set mF : M → theory_with_continuous_lub T → ℝ := fun i => Sum.elim (h_main_obtain_2 i) (fun w => h_diag_component i w.1)
  set power_bound_formula : M → theory_with_continuous_lub T → ℝ := fun i => Sum.elim (μB i) (fun w => h_measure_prop i w.1)
  have isderm_implies_homogeneity : ∀ i p, 0 < mF i p := fun i p => by
    cases p with
    | inl v => exact mu_nonzero i v
    | inr w => exact h_fourth_obtained i w.1
  have h_abs_m_bound : ∀ i p, 0 < power_bound_formula i p := fun i p => by
    cases p with
    | inl v => exact hμB i v
    | inr w => exact h_measure_2 i w.1
  set lF : M → theory_with_continuous_lub T → ℝ := fun i p => Real.log (mF i p)
  set h_lin_indep_4 : M → theory_with_continuous_lub T → ℝ := fun i p => Real.log (power_bound_formula i p)
  set lam : M → theory_with_continuous_lub T → ℝ := fun i p => max (lF i p) (h_lin_indep_4 i p)
  set min_inv_bound : M → theory_with_continuous_lub T → ℝ := fun i p => min (lF i p) (h_lin_indep_4 i p)
  set valuation_sum_fn : theory_with_continuous_lub T → ℝ := fun p => ∑ s ∈ Sc ∪ s_prime, max 0 (Real.log (p.place_type_to_absolute_value s)) with h_v_le_l
  set rank_bound_height_bound_monomial_system : theory_with_continuous_lub T → ℝ := fun p => Real.log (max 1 (p.place_type_to_absolute_value (N : F)) * max 1 (p.place_type_to_absolute_value (N : F)⁻¹))
    with hrN
  have nonneg_sum : ∀ p, 0 ≤ valuation_sum_fn p := fun p => Finset.sum_nonneg fun g _ => le_max_left _ _
  have h_rank_nonneg_2 : ∀ p, 0 ≤ rank_bound_height_bound_monomial_system p := fun p =>
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
  have h_digit_map : ∀ p : theory_with_continuous_lub T, ∀ s ∈ Sc ∪ s_prime, p.place_type_to_absolute_value s ≤ Real.exp (valuation_sum_fn p) := fun p s hs => by
    by_cases h0 : s = 0
    · rw [h0, map_zero]; exact (Real.exp_pos _).le
    · have hpos : 0 < p.place_type_to_absolute_value s := (AbsoluteValue.pos_iff p.place_type_to_absolute_value).2 h0
      calc p.place_type_to_absolute_value s = Real.exp (Real.log (p.place_type_to_absolute_value s)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (valuation_sum_fn p) := Real.exp_le_exp.2 ((le_max_right 0 _).trans
            (Finset.single_le_sum (f := fun s => max 0 (Real.log (p.place_type_to_absolute_value s)))
              (fun s _ => le_max_left _ _) hs))
  have h_one_le_nu : ∀ p, 1 ≤ Real.exp (valuation_sum_fn p) := fun p => Real.one_le_exp (nonneg_sum p)
  have h_log_min_eq : ∀ i p, Real.log (min (mF i p) (power_bound_formula i p)) = min_inv_bound i p := fun i p =>
    log_min_eq_min_log_absval_log_bounds (isderm_implies_homogeneity i p) (h_abs_m_bound i p)
  have h_log_max_eq : ∀ i p, Real.log (max (mF i p) (power_bound_formula i p)) = lam i p := fun i p =>
    log_max_eq_max_log_absval_log_bounds (isderm_implies_homogeneity i p) (h_abs_m_bound i p)
  have h_valuation_cond_5 : ∀ p : theory_with_continuous_lub T, ∀ i, ∀ u ∈ Ξ i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.place_type_to_absolute_value (z.val (P.pd (.inr i) u / u)) ≤ mF i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact h_last_component_3 i v u hu
    | inr w => exact h_seventh_component i w.1 u hu (hadm w rfl)
  have valuation_unit_condition_2 : ∀ p : theory_with_continuous_lub T, ∀ i, ∀ u ∈ h_dense_subspace i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.place_type_to_absolute_value (z.val (P.pd (.inr i) u / u)) ≤ power_bound_formula i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact h_mu_b i v u hu
    | inr w => exact h_sieve_cond i w.1 u hu (hadm w rfl)
  set option_condition : theory_with_continuous_lub T → Prop := fun p => ∀ w : T, p = .inr w → ¬ ∀ c' ∈ S', w.1 (z.val c') = 1
  have hcases : ∀ p : theory_with_continuous_lub T, option_condition p ∨ ∃ w : T, p = .inr w ∧ ∀ c' ∈ S', w.1 (z.val c') = 1 := fun p => by
    cases p with
    | inl v => exact Or.inl fun w h => absurd h Sum.inl_ne_inr
    | inr w =>
      by_cases hw : ∀ c' ∈ S', w.1 (z.val c') = 1
      · exact Or.inr ⟨w, rfl, hw⟩
      · exact Or.inl fun w' h => by cases Sum.inr_injective h; exact hw
  have place_type_bound : ∀ p, option_condition p → ∀ i, ∀ u ∈ Ξ i, p.place_type_to_absolute_value (z.val (P.pd (.inr i) u / u)) ≤ mF i p :=
    fun p hb i u hu => h_valuation_cond_5 p i u hu fun w hp hg => absurd hg (hb w hp)
  have h_place_bound_6 : ∀ p, option_condition p → ∀ i, ∀ u ∈ h_dense_subspace i, p.place_type_to_absolute_value (z.val (P.pd (.inr i) u / u)) ≤ power_bound_formula i p :=
    fun p hb i u hu => valuation_unit_condition_2 p i u hu fun w hp hg => absurd hg (hb w hp)
  have cone_satisfaction : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ i,
      (∀ a, w.1 (z.val (one_point_coords P (.inr i) a)) ≤ min (mF i (.inr w)) (power_bound_formula i (.inr w))) ∧
      ∀ a b, w.1 (z.val (one_point_coords P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (one_point_coords P (.inr i) b)) ≤
          min (mF i (.inr w)) (power_bound_formula i (.inr w)) ^ 3 := by
    intro w hw i
    obtain ⟨u, hu, h1, hs, hW⟩ := h_exists_unit i w.1 hw
    have hxu := hxv i u hu
    have heq : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) =
        w.1 (z.val (P.x (.inr i) (𝓑.D u))) := by
      rw [h_valuation_derivation i _ (Finset.mem_union_left _ hxu.1), pd_x_same_index, map_div₀, h1, div_one]
    have hadm : ∀ w' : T, (Sum.inr w : theory_with_continuous_lub T) = .inr w' → (∀ c' ∈ S', w'.1 (z.val c') = 1) →
        w'.1 (z.val (P.x (.inr i) u)) = 1 := fun w' hw' _ => by
      cases Sum.inr_injective hw'; exact h1
    have hF : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ mF i (.inr w) :=
      h_valuation_cond_5 (.inr w) i _ hxu.1 hadm
    have hB : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ power_bound_formula i (.inr w) :=
      valuation_unit_condition_2 (.inr w) i _ hxu.2 hadm
    rw [heq] at hF hB
    have hm := le_min hF hB
    exact ⟨fun a => (hs a).trans hm, fun a b => (hW a b).trans (pow_le_pow_left₀ (by positivity) hm 3)⟩
  have val_le_one : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ s ∈ Sc, w.1 s ≤ 1 := fun w hw s hs =>
    ((sign_to_zmod2 w.1).1 hw s (h_sc_subset hs)).le
  have hN1 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → w.1 (N : F) = 1 := fun w hw =>
    (sign_to_zmod2 w.1).1 hw _ h_contradiction_2
  have h_norm_convergence : ∀ w : T, IsNonarchimedean (theory_with_continuous_lub.place_type_to_absolute_value (Sum.inr w : theory_with_continuous_lub T)) := fun w x y =>
    FinitePlace.add_le w.1 x y
  have pos_log_bound : ∀ p : theory_with_continuous_lub T, IsNonarchimedean p.place_type_to_absolute_value ∨ ∀ n : ℕ, (n : ℝ) ≤ p.place_type_to_absolute_value n := fun p => by
    cases p with
    | inl v =>
      right
      intro n
      show (n : ℝ) ≤ v (n : F)
      rw [infinite_place_nat_eq_self_absval_log_bounds]
    | inr w => exact Or.inl (h_norm_convergence w)
  set η : ℝ := 1 / (k + 1) with hη
  have h_cc_nonzero : 0 ≤ η := by positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have zmod_two : ∀ i p, Real.log (p.place_type_to_absolute_value (z.val (h i))) ≤ r * min_inv_bound i p + η * r * valuation_sum_fn p + rank_bound_height_bound_monomial_system p := by
    intro i p
    have hμ : ∀ i, 0 < min (mF i p) (power_bound_formula i p) := fun i => lt_min (isderm_implies_homogeneity i p) (h_abs_m_bound i p)
    have hpos : 0 < p.place_type_to_absolute_value (z.val (h i)) := (AbsoluteValue.pos_iff _).2 (hh i)
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := ((h_place_condition p.place_type_to_absolute_value _ (pos_log_bound p) hμ).1 (Real.exp (valuation_sum_fn p)) (h_one_le_nu p)
        (fun s hs => h_digit_map p s (Finset.mem_union_left _ hs)) (fun s hs => h_digit_map p s (Finset.mem_union_right _ hs))
        (fun i u hu => le_min (place_type_bound p hb i u (hc i u hu).1) (h_place_bound_6 p hb i u (hc i u hu).2))).1 i
      beta_reduce at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
      have hLp : 0 < max 1 (p.place_type_to_absolute_value (N : F)) * max 1 (p.place_type_to_absolute_value (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hl := Real.log_le_log hpos homogeneous_poly_eval_bound_galois_valuation_analytic_structure
      rw [Real.log_mul (mul_pos hLp (pow_pos (hμ i) r)).ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
        Real.log_mul hLp.ne' (pow_pos (hμ i) r).ne', Real.log_pow, Real.log_rpow (Real.exp_pos _), Real.log_exp,
        h_log_min_eq] at hl
      have h_rank_bound_3 : rank_bound_height_bound_monomial_system p = Real.log (max 1 (p.place_type_to_absolute_value (N : F)) * max 1 (p.place_type_to_absolute_value (N : F)⁻¹)) := rfl
      have : (r : ℝ) / (k + 1) * valuation_sum_fn p = η * r * valuation_sum_fn p := by rw [hη]; ring
      linarith
    · have hgd := ((h_place_condition _ _ (pos_log_bound _) hμ).2 (h_norm_convergence w) (val_le_one w hw) (hN1 w hw)
        (fun i a => (cone_satisfaction w hw i).1 a)).1 i
      have hl := Real.log_le_log hpos hgd
      rw [Real.log_pow, h_log_min_eq] at hl
      have h1 : 0 ≤ η * r * valuation_sum_fn (.inr w) := by have := nonneg_sum (.inr w); positivity
      have := h_rank_nonneg_2 (.inr w)
      linarith
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN
  have n_ge_one : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have rank_bound_eq_log : ∀ v : InfinitePlace F, rank_bound_height_bound_monomial_system (.inl v) = Real.log N := fun v => by
    show Real.log (max 1 (v (N : F)) * max 1 (v (N : F)⁻¹)) = _
    rw [map_inv₀, infinite_place_nat_eq_self_absval_log_bounds, max_eq_right n_ge_one, max_eq_left (inv_le_one_of_one_le₀ n_ge_one), mul_one]
  have h_rank_bound_formula : ∀ w : T, rank_bound_height_bound_monomial_system (.inr w) = Real.log (max 1 (w.1 (N : F)⁻¹)) := fun w => by
    show Real.log (max 1 (w.1 (N : F)) * max 1 (w.1 (N : F)⁻¹)) = _
    rw [max_eq_left (finite_place_nat_le_one_absval_log_bounds w.1 N), one_mul]
  have hsupp : ∀ w : FinitePlace F, Real.log (max 1 (w (N : F)⁻¹)) ≠ 0 → w ∈ T := fun w hw => by
    by_contra h_w_mem_t
    have h0 : Real.log (w (N : F)) = 0 := by
      by_contra h; exact h_w_mem_t (h_moller_condition _ h_exp_decay_bound w h)
    have theta_nonvanishing : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : w (N : F) = 1 := Real.eq_one_of_pos_of_log_eq_zero ((AbsoluteValue.pos_iff _).2 theta_nonvanishing) h0
    apply hw
    rw [map_inv₀, h1, inv_one, max_self, Real.log_one]
  have valuation_sum_eq_log : ∑ p : theory_with_continuous_lub T, p.action_2 * rank_bound_height_bound_monomial_system p = 2 * Real.log N := by
    have h1 : ∑ p : theory_with_continuous_lub T, p.action_2 * rank_bound_height_bound_monomial_system p = ∑ p : theory_with_continuous_lub T, p.action_2 *
        Sum.elim (fun _ => Real.log N) (fun w : T => Real.log (max 1 (w.1 (N : F)⁻¹))) p :=
      Finset.sum_congr rfl fun p _ => by
        cases p with
        | inl v => rw [rank_bound_eq_log v]; rfl
        | inr w => rw [h_rank_bound_formula w]; rfl
    have h2 := place_sum_split T (fun _ => Real.log N) (fun w => Real.log (max 1 (w (N : F)⁻¹))) hsupp
    rw [h1]
    refine h2.trans ?_
    rw [(h_log_factorial_bound F N hN).2, ← Finset.sum_mul,
      show (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F by exact_mod_cast InfinitePlace.sum_mult_eq]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    field_simp
    ring
  set V : ℝ := ∑ p : theory_with_continuous_lub T, p.action_2 * valuation_sum_fn p with hV
  set ρ : ℝ := 2 * Real.log N with h_rho_def_2
  have h_delta_bound_3 : 0 ≤ ρ := by have := Real.log_natCast_nonneg N; positivity
  have hwt : ∀ p : theory_with_continuous_lub T, 0 ≤ p.action_2 := fun p => p.pair_integral_nonneg
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (nonneg_sum p)
  have h_approx_bound_8 : V ≤ (Sc.card + s_prime.card) * Hc := by
    have prime_spec : V = ∑ s ∈ Sc ∪ s_prime, ht s := by
      rw [hV]
      simp only [h_v_le_l, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [height_as_weighted_log_sum T s (h_moller_condition s (hXs s hs))]
    rw [prime_spec]
    calc ∑ s ∈ Sc ∪ s_prime, ht s ≤ ∑ _s ∈ Sc ∪ s_prime, Hc := Finset.sum_le_sum fun s hs => h_height_bound_8 s hs
      _ = (Sc ∪ s_prime).card * Hc := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Sc.card + s_prime.card) * Hc := by
        gcongr
        exact_mod_cast Finset.card_union_le Sc s_prime
  set lo : ℝ := η * V + ρ / r with hlo
  have h_lo_nonneg_2 : 0 ≤ lo := by positivity
  have exists_orthogonal_nilpotent_element : ∀ i, -lo ≤ ∑ p : theory_with_continuous_lub T, p.action_2 * min (lF i p) (h_lin_indep_4 i p) := fun i => by
    have height_bound_with_discriminant_height_and_lattice_definitions : z.val (h i) ∈ X := h_pow_bound_9 i _ (Or.inl rfl)
    have := weighted_sum_ineq (theory_with_continuous_lub T) theory_with_continuous_lub.action_2 (fun p => Real.log (p.place_type_to_absolute_value (z.val (h i)))) (min_inv_bound i) valuation_sum_fn rank_bound_height_bound_monomial_system r η hr'
      hwt (valuation_log_sum_zero _ height_bound_with_discriminant_height_and_lattice_definitions (hh i)) (zmod_two i)
    rw [valuation_sum_eq_log] at this
    rw [hlo]
    linarith
  have h_sum_eq_5 : ∀ i, ∑ p : theory_with_continuous_lub T, p.action_2 * lF i p =
      (∑ v, v.mult * Real.log (h_main_obtain_2 i v) + ∑ᶠ w, Real.log (h_diag_component i w)) / finrank ℚ F := fun i => by
    rw [← place_sum_split T (fun v => Real.log (h_main_obtain_2 i v)) (fun w => Real.log (h_diag_component i w))
      (fun w hw => hTν (.inl i) w (fun h1 : h_diag_component i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have h_sum_action : ∀ i, ∑ p : theory_with_continuous_lub T, p.action_2 * h_lin_indep_4 i p =
      (∑ v, v.mult * Real.log (μB i v) + ∑ᶠ w, Real.log (h_measure_prop i w)) / finrank ℚ F := fun i => by
    rw [← place_sum_split T (fun v => Real.log (μB i v)) (fun w => Real.log (h_measure_prop i w))
      (fun w hw => hTν (.inr i) w (fun h1 : h_measure_prop i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have hFE : ∑ i, ∑ p : theory_with_continuous_lub T, p.action_2 * lF i p ≤ E := by simp only [h_sum_eq_5]; exact hEF
  have h_sup_le_sup : ∑ i, ∑ p : theory_with_continuous_lub T, p.action_2 * h_lin_indep_4 i p ≤ E := by simp only [h_sum_action]; exact hb_applied
  have hz1 := fun i => weighted_sum_min_max_bound theory_with_continuous_lub.action_2 hwt lF h_lin_indep_4 h_lo_nonneg_2 hFE h_sup_le_sup exists_orthogonal_nilpotent_element i
  set U : ℝ := 2 * E + (2 * Fintype.card M + 1) * lo with hU
  have h_bound_29 : 0 ≤ U := by positivity
  have action_sum_le_bound : ∀ i, ∑ p : theory_with_continuous_lub T, p.action_2 * lam i p ≤ U := fun i => (hz1 i).2
  have : Nonempty 𝓑.witt_polynomial_data_index_type := ⟨a₀⟩
  have hc0 : ∀ a, c a ≠ 0 := fun a => (coeff_nonzero_bound a).1
  have h_valuation_in_set : ∀ a, ∀ i ∉ Set.range j, matrix_vector_product_heights_valuations_kahler P j a i ∈ z.A ∧ (matrix_vector_product_heights_valuations_kahler P j a i)⁻¹ ∈ z.A :=
    fun a i hi => ⟨h_val_nonzero_in_set (h_forall_k_j a i hi), inv_in_a (h_forall_k_j a i hi)⟩
  have h_coeff_bounded : ∀ i, ∀ u ∈ Ξ i ∪ h_dense_subspace i, P.pd (.inr i) u / u ∈ z.A := fun i u hu => by
    rw [div_eq_mul_inv]; exact z.A.mul_mem (hfA i u hu).2.1 (hfA i u hu).1.2
  have exp_eq_max : ∀ i p, Real.exp (lam i p) = max (mF i p) (power_bound_formula i p) := fun i p => by
    rw [← h_log_max_eq, Real.exp_log (lt_max_of_lt_left (isderm_implies_homogeneity i p))]
  have h_val_eq : ∀ a i, z.val (matrix_vector_product_heights_valuations_kahler P j a i) =
      ∑ b, z.val (matrix_entry_inverse P j a b) * z.val (one_point_coords P (.inr i) b) := fun a i => by
    unfold matrix_vector_product_heights_valuations_kahler
    rw [val_sum_on_A z _ _ (fun b _ => z.A.mul_mem (hdc a b) (discrete_gaussian_lattice i b).1)]
    exact Finset.sum_congr rfl fun b _ => valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (hdc a b) (discrete_gaussian_lattice i b).1
  have h_option_cond : ∀ p, option_condition p → ∀ i l, l ≠ i →
      p.place_type_to_absolute_value (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ max (mF i p) (power_bound_formula i p) := by
    intro p hb i l hl
    have hm := hdiff i l hl
    have heq : (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ =
        z.val (P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) / (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)) := by
      rw [h_valuation_derivation i _ hm, pd_x_diff_t P hl, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, one_div]
    rw [heq]
    rcases Finset.mem_union.1 hm with hm' | hm'
    · exact (place_type_bound p hb i _ hm').trans (le_max_left _ _)
    · exact (h_place_bound_6 p hb i _ hm').trans (le_max_right _ _)
  have log_witness_bound : ∀ a (p : theory_with_continuous_lub T), Real.log (∏ b, max (mF (j b) p) (power_bound_formula (j b) p) ^ e a b) =
      ∑ b, (e a b : ℝ) * lam (j b) p := fun a p => by
    rw [Real.log_prod (fun b _ => pow_ne_zero _ (lt_max_of_lt_left (isderm_implies_homogeneity (j b) p)).ne')]
    exact Finset.sum_congr rfl fun b _ => by rw [Real.log_pow, h_log_max_eq]
  have h_r_exists : ∀ a (p : theory_with_continuous_lub T), ∑ b, (e a b : ℝ) * lam (j b) p ≤
      rank_bound_height_bound_monomial_system p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * valuation_sum_fn p := fun a p => by
    have := h_rank_nonneg_2 p
    have : 0 ≤ η * m a * valuation_sum_fn p := by have := nonneg_sum p; positivity
    linarith
  have parameter_bundle_sections : ∀ a (i : {i : M // i ∉ Set.range j}) (p : theory_with_continuous_lub T),
      Real.log (p.place_type_to_absolute_value (c a)) +
          m a * (Real.log (p.place_type_to_absolute_value (z.val (matrix_vector_product_heights_valuations_kahler P j a i.1))) - lam i.1 p) ≤
        rank_bound_height_bound_monomial_system p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * valuation_sum_fn p := by
    intro a i p
    have hμ : ∀ i, 0 < max (mF i p) (power_bound_formula i p) := fun i => lt_max_of_lt_left (isderm_implies_homogeneity i p)
    have cons_le_sum_pairs : c a * z.val (matrix_vector_product_heights_valuations_kahler P j a i.1) ^ m a ≠ 0 :=
      mul_ne_zero (hc0 a) (pow_ne_zero _ (h_forall_k_j a i.1 i.2))
    have nonvanishing_log_representation : Real.log (p.place_type_to_absolute_value (c a * z.val (matrix_vector_product_heights_valuations_kahler P j a i.1) ^ m a)) =
        Real.log (p.place_type_to_absolute_value (c a)) + m a * Real.log (p.place_type_to_absolute_value (z.val (matrix_vector_product_heights_valuations_kahler P j a i.1))) := by
      rw [absval_log_mul _ (hc0 a) (pow_ne_zero _ (h_forall_k_j a i.1 i.2)), absval_log_pow]
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := ((h_place_condition p.place_type_to_absolute_value _ (pos_log_bound p) hμ).1 (Real.exp (valuation_sum_fn p)) (h_one_le_nu p)
        (fun s hs => h_digit_map p s (Finset.mem_union_left _ hs)) (fun s hs => h_digit_map p s (Finset.mem_union_right _ hs))
        (fun i u hu => (place_type_bound p hb i u (hc i u hu).1).trans (le_max_left _ _))).2 (h_option_cond p hb) a i.1
      beta_reduce at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
      have hLp : 0 < max 1 (p.place_type_to_absolute_value (N : F)) * max 1 (p.place_type_to_absolute_value (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hB : 0 < (∏ b, max (mF (j b) p) (power_bound_formula (j b) p) ^ e a b) * max (mF i.1 p) (power_bound_formula i.1 p) ^ m a *
          Real.exp (valuation_sum_fn p) ^ ((m a : ℝ) / (k + 1)) :=
        mul_pos (mul_pos (Finset.prod_pos fun b _ => pow_pos (hμ (j b)) _) (pow_pos (hμ i.1) _))
          (Real.rpow_pos_of_pos (Real.exp_pos _) _)
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 cons_le_sum_pairs) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
      rw [Real.log_mul hLp.ne' hB.ne', log_product_power_expansion (fun b => max (mF (j b) p) (power_bound_formula (j b) p)) (e a) _ _ _ (m a)
        (fun b => hμ (j b)) (hμ i.1) (Real.exp_pos _), Real.log_exp, nonvanishing_log_representation, h_log_max_eq] at hl
      simp only [h_log_max_eq] at hl
      have h_rank_bound_3 : rank_bound_height_bound_monomial_system p = Real.log (max 1 (p.place_type_to_absolute_value (N : F)) * max 1 (p.place_type_to_absolute_value (N : F)⁻¹)) := rfl
      have : (m a : ℝ) / (k + 1) * valuation_sum_fn p = η * m a * valuation_sum_fn p := by rw [hη]; ring
      linarith
    · have hgd := ((h_place_condition _ _ (pos_log_bound _) hμ).2 (h_norm_convergence w) (val_le_one w hw) (hN1 w hw)
        (fun i a => ((cone_satisfaction w hw i).1 a).trans min_le_max)).2 a
      have hdl := nonarchimedean_scaled_sum_pow_bound (theory_with_continuous_lub.place_type_to_absolute_value (Sum.inr w : theory_with_continuous_lub T)) (h_norm_convergence w) (c a)
        (fun b => z.val (matrix_entry_inverse P j a b)) (fun b => z.val (one_point_coords P (.inr i.1) b)) (m a) _
        (max (mF i.1 (.inr w)) (power_bound_formula i.1 (.inr w))) (hμ i.1).le hgd
        (fun b => ((cone_satisfaction w hw i.1).1 b).trans min_le_max)
      rw [← h_val_eq] at hdl
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 cons_le_sum_pairs) hdl
      rw [nonvanishing_log_representation, Real.log_mul (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ (j b)).ne')
        (pow_ne_zero _ (hμ i.1).ne'), log_witness_bound, Real.log_pow, h_log_max_eq] at hl
      have := h_r_exists a (.inr w)
      linarith
  set o' : {i : M // i ∉ Set.range j} := ⟨o, ho⟩
  set L : 𝓑.witt_polynomial_data_index_type → {i : M // i ∉ Set.range j} → theory_with_continuous_lub T → ℝ :=
    fun a i p => Real.log (p.place_type_to_absolute_value (z.val (matrix_vector_product_heights_valuations_kahler P j a i.1)))
  set supported_by_K_only : 𝓑.witt_polynomial_data_index_type → theory_with_continuous_lub T → ℝ := fun a p => Real.log (p.place_type_to_absolute_value (c a))
  set w_fn_to_o : {i : M // i ∉ Set.range j} → theory_with_continuous_lub T → ℝ := fun i => lam i.1
  set R : 𝓑.witt_polynomial_data_index_type → theory_with_continuous_lub T → ℝ := fun a p => rank_bound_height_bound_monomial_system p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * valuation_sum_fn p
  set right_mul_end : 𝓑.witt_polynomial_data_index_type → ℝ := fun a => (m a : ℝ) with h_abs_m_eq
  have h_growth_factor_eq : ∀ a i, ratio_def P j o a₀ a i = matrix_vector_product_heights_valuations_kahler P j a i * (matrix_vector_product_heights_valuations_kahler P j a o)⁻¹ *
      (matrix_vector_product_heights_valuations_kahler P j a₀ i)⁻¹ * matrix_vector_product_heights_valuations_kahler P j a₀ o := fun a i => by
    simp only [ratio_def, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have h_four_le_v : ∀ a, ∀ i ∉ Set.range j,
      z.val (matrix_vector_product_heights_valuations_kahler P j a i * (matrix_vector_product_heights_valuations_kahler P j a o)⁻¹ * (matrix_vector_product_heights_valuations_kahler P j a₀ i)⁻¹ * matrix_vector_product_heights_valuations_kahler P j a₀ o) =
      z.val (matrix_vector_product_heights_valuations_kahler P j a i) * (z.val (matrix_vector_product_heights_valuations_kahler P j a o))⁻¹ * (z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i))⁻¹ *
        z.val (matrix_vector_product_heights_valuations_kahler P j a₀ o) := fun a i hi => by
    have h1 := (h_valuation_in_set a i hi).1
    have h2 := (h_valuation_in_set a o ho).1
    have h2' := (h_valuation_in_set a o ho).2
    have h3 := (h_valuation_in_set a₀ i hi).1
    have h_g3_fixed := (h_valuation_in_set a₀ i hi).2
    have h4 := (h_valuation_in_set a₀ o ho).1
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (z.A.mul_mem (z.A.mul_mem h1 h2') h_g3_fixed) h4, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (z.A.mul_mem h1 h2') h_g3_fixed,
      valuation_preserves_multiplication_valuation_ring_hom_and_derivations z h1 h2', rel_inv_eq_inv_val z h2 h2', rel_inv_eq_inv_val z h3 h_g3_fixed]
  have h_log_neg : ∀ a (i : {i : M // i ∉ Set.range j}) (p : theory_with_continuous_lub T),
      Real.log (p.place_type_to_absolute_value (z.val (ratio_def P j o a₀ a i.1))) = L a i p - L a o' p - L a₀ i p + L a₀ o' p :=
    fun a i p => by
      rw [h_growth_factor_eq, h_four_le_v a i.1 i.2, map_mul, map_mul, map_mul, map_inv₀, map_inv₀]
      exact log_product_quotient ((AbsoluteValue.pos_iff _).2 (h_forall_k_j a i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (h_forall_k_j a o ho)) ((AbsoluteValue.pos_iff _).2 (h_forall_k_j a₀ i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (h_forall_k_j a₀ o ho))
  have coordinate_projection_convergence : ∀ i : {i : M // i ∉ Set.range j}, i.1 ≠ o → ∀ p : theory_with_continuous_lub T,
      Real.log (p.place_type_to_absolute_value (z.val (ratio_mod_p P j o a₀ a₁ i.1))) ≤
          w_fn_to_o i p + L a₁ i p - L a₁ o' p - 2 * L a₀ i p + L a₀ o' p ∨
        Real.log (p.place_type_to_absolute_value (z.val (ratio_mod_p P j o a₀ a₁ i.1))) ≤ L a₀ o' p - L a₁ o' p +
          (R a₀ p - supported_by_K_only a₀ p) / right_mul_end a₀ + (R a₁ p - supported_by_K_only a₁ p) / right_mul_end a₁ + 3 * w_fn_to_o i p - 3 * L a₀ i p := by
    intro i fiber_card_bound_2 p
    have hi' : i.1 ∉ insert o (Set.range j) := fun h => (Set.mem_insert_iff.1 h).elim fiber_card_bound_2 i.2
    have hs0 : z.val (ratio_mod_p P j o a₀ a₁ i.1) ≠ 0 := group_action_jet_smoothness i.1 hi'
    have const_integrable := h_forall_k_j a₁ i.1 i.2
    have h_bound_16 := h_forall_k_j a₁ o ho
    have h_coeff_zero_4 := h_forall_k_j a₀ i.1 i.2
    have h_applied_4 := h_forall_k_j a₀ o ho
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · left
      have h_in_set : ratio_def P j o a₀ a₁ i.1 ∈ Ξ i.1 := log_height_rational_bound i.1 hi'
      have hrm : ratio_def P j o a₀ a₁ i.1 ∈ Ξ i.1 ∪ h_dense_subspace i.1 := Finset.mem_union_left _ h_in_set
      have hr0 : ratio_def P j o a₀ a₁ i.1 ≠ 0 := hnez (weighted_monomial_function i.1 _ hrm).1
      have complex_sign_to_zmod2 := valuation_ratio_identity_absval_log_bounds P j o a₀ a₁ i.1 z hr0 (h_coeff_bounded i.1 _ hrm) (hfA i.1 _ hrm).1.1
        (h_valuation_in_set a₀ i.1 i.2).1 (h_valuation_in_set a₀ i.1 i.2).2 (by rw [h_growth_factor_eq, h_four_le_v a₁ i.1 i.2])
      have hq : p.place_type_to_absolute_value (z.val (P.pd (.inr i.1) (ratio_def P j o a₀ a₁ i.1) / ratio_def P j o a₀ a₁ i.1)) ≤
          Real.exp (lam i.1 p) := by
        rw [exp_eq_max]
        exact (place_type_bound p hb i.1 _ h_in_set).trans (le_max_left _ _)
      exact absval_log_rational_expression_bound p.place_type_to_absolute_value complex_sign_to_zmod2 hs0 const_integrable h_bound_16 h_coeff_zero_4 h_applied_4 hq
    · right
      have hμ : ∀ i, 0 < max (mF i (.inr w)) (power_bound_formula i (.inr w)) := fun i => lt_max_of_lt_left (isderm_implies_homogeneity i _)
      have hgd := ((h_place_condition _ _ (pos_log_bound _) hμ).2 (h_norm_convergence w) (val_le_one w hw) (hN1 w hw)
        (fun i a => ((cone_satisfaction w hw i).1 a).trans min_le_max)).2
      have complex_sign_to_zmod2 := valuation_determinant_formula P j a₀ a₁ z i.2 (Ne.symm fiber_card_bound_2) (h_valuation_in_set a₀ i.1 i.2).1
        (h_valuation_in_set a₀ i.1 i.2).2 (h_valuation_in_set a₁ i.1 i.2).1 (h_valuation_in_set a₀ o ho).1 (h_valuation_in_set a₁ o ho).1 (h_valuation_in_set a₁ o ho).2 hdc
        (discrete_gaussian_lattice i.1) (hnez h_coeff_zero_4) (hnez h_applied_4) (hnez h_bound_16)
      have hα : ∀ a', ∀ b, theory_with_continuous_lub.place_type_to_absolute_value (Sum.inr w : theory_with_continuous_lub T) (z.val (matrix_entry_inverse P j a' b)) ≤
          Real.exp ((R a' (.inr w) - supported_by_K_only a' (.inr w)) / right_mul_end a') := fun a' b =>
        absval_exp_bound_from_log _ (coeff_nonzero_bound a').1 (coeff_nonzero_bound a').2.1 (hgd a' b) (by rw [log_witness_bound]; exact h_r_exists a' (.inr w))
      exact absval_log_determinant_like_bound (theory_with_continuous_lub.place_type_to_absolute_value (Sum.inr w : theory_with_continuous_lub T)) lattice_hom_data (h_norm_convergence w)
        (fun b => z.val (one_point_coords P (.inr i.1) b))
        (fun b => z.val (P.x (.inr i.1) (𝓑.D (𝓑.s b)))) (fun b => z.val (matrix_entry_inverse P j a₀ b))
        (fun b => z.val (matrix_entry_inverse P j a₁ b)) (lam := lam i.1 (.inr w)) complex_sign_to_zmod2 hs0 h_applied_4 h_bound_16 h_coeff_zero_4
        (fun a b => ((cone_satisfaction w hw i.1).2 a b).trans (by
          rw [exp_eq_max]; exact pow_le_pow_left₀ (lt_min (isderm_implies_homogeneity _ _) (h_abs_m_bound _ _)).le min_le_max 3)) (hα a₀) (hα a₁)
  have c_witness : ∀ a, ∑ p : theory_with_continuous_lub T, p.action_2 * supported_by_K_only a p = 0 := fun a => valuation_log_sum_zero _ (h_analytic_at_2 a) (coeff_nonzero_bound a).1
  have h_weight_bound_2 : ∀ a (i : {i : M // i ∉ Set.range j}), ∑ p : theory_with_continuous_lub T, p.action_2 * L a i p = 0 := fun a i =>
    valuation_log_sum_zero _ (h_pow_bound_9 i.1 _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))) (h_forall_k_j a i.1 i.2)
  have floor_log_pos : ∀ a, 0 < right_mul_end a := fun a => by simp only [h_abs_m_eq]; exact_mod_cast (coeff_nonzero_bound a).2.1
  set g₂ : ℝ := Fintype.card 𝓑.witt_polynomial_data_index_type * 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type with hg₂
  set Q : ℝ := ρ + g₂ * U + η * V with q_zero_eq
  have hQ : ∀ a, (∑ p : theory_with_continuous_lub T, p.action_2 * R a p) / right_mul_end a ≤ Q := fun a => by
    have := linear_combination_bound_slack_variable_bounds theory_with_continuous_lub.action_2 rank_bound_height_bound_monomial_system valuation_sum_fn (fun b => lam (j b)) (fun b => (e a b : ℝ)) (m a) η ρ U V
      valuation_sum_eq_log h_delta_bound_3 (by exact_mod_cast (coeff_nonzero_bound a).2.1) h_cc_nonzero (fun b => ⟨by positivity, by exact_mod_cast (coeff_nonzero_bound a).2.2 b⟩)
      h_bound_29 (fun b => action_sum_le_bound (j b)) le_rfl
    calc _ ≤ _ := this
      _ = Q := by rw [q_zero_eq, hg₂]
  have hUI : ∀ i : {i : M // i ∉ Set.range j}, ∑ p : theory_with_continuous_lub T, p.action_2 * w_fn_to_o i p ≤ U := fun i => action_sum_le_bound i.1
  set h_zero_smul : ℝ := (Sc.card + s_prime.card) * Hc / (k + 1) + 2 * Real.log N with l_pos
  have h_eta_in_v : η * V ≤ (Sc.card + s_prime.card) * Hc / (k + 1) := by
    rw [hη, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h_approx_bound_8 (by positivity)
  have h_mem_cast : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hρr : ρ / r ≤ ρ := div_le_self h_delta_bound_3 (by exact_mod_cast hr)
  have lo_le_bound : lo ≤ h_zero_smul := by rw [hlo, l_pos]; linarith
  have h_rho : ρ ≤ h_zero_smul := by
    rw [l_pos]; have : 0 ≤ (Sc.card + s_prime.card) * Hc / (k + 1) := by positivity
    linarith
  have h_eta_v_le_bound : η * V ≤ h_zero_smul := by rw [l_pos]; linarith
  have eta_v_nonneg : 0 ≤ η * V := mul_nonneg h_cc_nonzero hV0
  have h_sum_bound_9 := linear_combination_bound_absval_log_bounds (height_bound_exponent_core_height_inequality := Fintype.card M) (g₂ := g₂) (E := E) (h_zero_smul := h_zero_smul) (lo := lo) (ρ := ρ)
    (eta_times_v := η * V) (U := U) (Q := Q) (Nat.cast_nonneg _) (by positivity) hE h_lo_nonneg_2 lo_le_bound h_delta_bound_3 h_rho eta_v_nonneg h_eta_v_le_bound rfl rfl
  have hκ : 100 * (1 + g₂) * (Fintype.card M + 1) = height_bound_constant_heights_valuations_kahler (Fintype.card M) (Fintype.card 𝓑.witt_polynomial_data_index_type) := by
    rw [hg₂, height_bound_constant_heights_valuations_kahler]
  rw [hκ] at h_sum_bound_9
  refine ⟨fun i => ?_, fun i hi i' hi' => ⟨fun a => ?_, ?_⟩⟩
  ·
    intro a b ha' hb' hadm
    have mem_xi : ∀ w, b () w ∈ Ξ i := fun w => by
      obtain ⟨u, hu, h_orthogonal⟩ := Finset.mem_map.1 (hb' () w)
      rw [← h_orthogonal]
      exact h0 i u hu
    have all_in_set : ∀ v, a () v ∈ Ξ i := fun v => by
      obtain ⟨u, hu, h_orthogonal⟩ := Finset.mem_map.1 (ha' () v)
      rw [← h_orthogonal]
      exact h0 i u hu
    have key : normalized_log_sum_heights_valuations_kahler (fun v => z.val (P.pd (.inr i) (a () v) / a () v))
        (fun w => z.val (P.pd (.inr i) (b () w) / b () w)) ≤ ∑ p : theory_with_continuous_lub T, p.action_2 * lF i p := by
      unfold normalized_log_sum_heights_valuations_kahler
      rw [← place_sum_split T (fun v => Real.log (v (z.val (P.pd (.inr i) (a () v) / a () v))))
        (fun w => Real.log (w (z.val (P.pd (.inr i) (b () w) / b () w))))
        (fun w hw => h_moller_condition _ (bounded_height_bound i _ (Finset.mem_union_left _ (mem_xi w))) w hw)]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hwt p)
      cases p with
      | inl v =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (house_zero_eq_zero_house_function_and_theta_polynomials i _ (Finset.mem_union_left _ (all_in_set v))))
          (h_last_component_3 i v _ (all_in_set v))
      | inr w =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (house_zero_eq_zero_house_function_and_theta_polynomials i _ (Finset.mem_union_left _ (mem_xi w.1))))
          (h_seventh_component i w.1 _ (mem_xi w.1) (fun hg => hadm w.1 hg ()))
    have h1 := (hz1 i).1
    refine (le_of_eq (Fintype.sum_unique _)).trans (key.trans ?_)
    have := mul_le_mul_of_nonneg_left lo_le_bound (Nat.cast_nonneg (Fintype.card M) : (0 : ℝ) ≤ Fintype.card M)
    linarith
  ·
    have h_upper_bound_10 : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    rw [height_as_weighted_log_sum T _ (h_moller_condition _ (h_pow_bound_9 i _ (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))))]
    have hr := ratio_bounded_by_two theory_with_continuous_lub.action_2 h_ratio_in_oval hwt L w_fn_to_o supported_by_K_only R right_mul_end Q U floor_log_pos c_witness h_weight_bound_2 parameter_bundle_sections hQ hUI a a₀ ⟨i, h_upper_bound_10⟩ o'
    have heq : ∑ p : theory_with_continuous_lub T, p.action_2 * max 0 (Real.log (p.place_type_to_absolute_value (z.val (ratio_def P j o a₀ a i)))) =
        ∑ p : theory_with_continuous_lub T, p.action_2 * max 0 (L a ⟨i, h_upper_bound_10⟩ p - L a o' p - L a₀ ⟨i, h_upper_bound_10⟩ p + L a₀ o' p) :=
      Finset.sum_congr rfl fun p _ => by rw [h_log_neg a ⟨i, h_upper_bound_10⟩ p]
    linarith [h_sum_bound_9.1]
  ·
    have h_upper_bound_10 : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    have h_i_not_in_range : i' ∉ Set.range j := fun h => hi' (Set.mem_insert_of_mem _ h)
    have fiber_card_bound_2 : i ≠ o := fun h => hi (h ▸ Set.mem_insert _ _)
    have h_neq_o : i' ≠ o := fun h => hi' (h ▸ Set.mem_insert _ _)
    have hs0 := group_action_jet_smoothness i hi
    have h_derivation_3 := group_action_jet_smoothness i' hi'
    have bound_coeff_in_x : z.val (ratio_mod_p P j o a₀ a₁ i) ∈ X := h_pow_bound_9 i _ (Or.inr (Or.inl rfl))
    have sc_bound_coefficient_mem : z.val (ratio_mod_p P j o a₀ a₁ i') ∈ X := h_pow_bound_9 i' _ (Or.inr (Or.inl rfl))
    rw [height_as_weighted_log_sum T _ (fun w hw => ?_)]
    · have max_diff_omegas_bound := max_difference_of_two_omegas_bound theory_with_continuous_lub.action_2 eventually_near_zero_2 hwt L w_fn_to_o supported_by_K_only R right_mul_end Q U a₀ a₁ o' ⟨i, h_upper_bound_10⟩ ⟨i', h_i_not_in_range⟩
        (fun p => Real.log (p.place_type_to_absolute_value (z.val (ratio_mod_p P j o a₀ a₁ i))))
        (fun p => Real.log (p.place_type_to_absolute_value (z.val (ratio_mod_p P j o a₀ a₁ i')))) floor_log_pos c_witness h_weight_bound_2 parameter_bundle_sections hQ hUI
        (valuation_log_sum_zero _ bound_coeff_in_x hs0) (valuation_log_sum_zero _ sc_bound_coefficient_mem h_derivation_3) (coordinate_projection_convergence ⟨i, h_upper_bound_10⟩ fiber_card_bound_2) (coordinate_projection_convergence ⟨i', h_i_not_in_range⟩ h_neq_o)
      have heq : ∑ p : theory_with_continuous_lub T, p.action_2 * max 0 (Real.log (p.place_type_to_absolute_value
            (z.val (ratio_mod_p P j o a₀ a₁ i) / z.val (ratio_mod_p P j o a₀ a₁ i')))) =
          ∑ p : theory_with_continuous_lub T, p.action_2 * max 0 (Real.log (p.place_type_to_absolute_value (z.val (ratio_mod_p P j o a₀ a₁ i))) -
            Real.log (p.place_type_to_absolute_value (z.val (ratio_mod_p P j o a₀ a₁ i')))) :=
        Finset.sum_congr rfl fun p _ => by
          rw [map_div₀, Real.log_div ((AbsoluteValue.pos_iff _).2 hs0).ne' ((AbsoluteValue.pos_iff _).2 h_derivation_3).ne']
      linarith [h_sum_bound_9.2]
    · have hw1 : w (z.val (ratio_mod_p P j o a₀ a₁ i)) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 hs0).ne'
      have exists_lift_with_decomposition : w (z.val (ratio_mod_p P j o a₀ a₁ i')) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 h_derivation_3).ne'
      rw [map_div₀, Real.log_div hw1 exists_lift_with_decomposition] at hw
      by_cases h1 : Real.log (w (z.val (ratio_mod_p P j o a₀ a₁ i))) = 0
      · exact h_moller_condition _ sc_bound_coefficient_mem w fun h2 => hw (by rw [h1, h2, sub_zero])
      · exact h_moller_condition _ bound_coeff_in_x w h1

end valuation_height_bounds_4.heights_valuations_kahler
