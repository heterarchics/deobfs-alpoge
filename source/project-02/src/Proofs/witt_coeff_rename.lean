import Proofs.flat_height_bound_proposal
import Proofs.ghost_witt_vector_complex
import Proofs.filtration_scaling_compat
import Proofs.frobenius_coeff_reindex
import Proofs.eval_index_map_compat

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds

namespace witt_coeff_power_rename

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem ev_const_nat_index {ι ι' : Type} (f : ι → ι') :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (fun l => teichm_ller_lift p (fun _ : ι' => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (f l)) =
      free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n f := by
  refine AlgHom.ext fun G => ?_
  rw [← evaluation_index_map_compatibility_filtration_height_bounds_2 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ ι ι' n f (teichm_ller_lift p (fun _ : ι' => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) G, ev_teichmuller_id]

theorem rename_commute_witt_coeff_power_rename_2 {ι ι' : Type} (f : ι → ι') (h : MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n f (map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h) =
      map_stab p (fun _ : ι' => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename f h) := by
  have e : (free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n f).comp (map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
      (map_stab p (fun _ : ι' => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp (rename f) :=
    algHom_ext fun l => by
      simp only [AlgHom.comp_apply, rename_X]
      exact main_result_35 p _ _ _ n f l
  exact DFunLike.congr_fun e h

theorem rename_commute_witt_coeff_power_rename_3 {ι ι' : Type} (f : ι → ι') (g : MvPolynomial ι ℤ) :
    free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n f (def_witt_coeff_power p n g) = def_witt_coeff_power p n (rename f g) := by
  rw [def_witt_coeff_power, def_witt_coeff_power, rename_commute_witt_coeff_power_rename_2, map_rename]

theorem composition_witt_coeff_power_rename {ι ι' ι'' : Type} (f : ι → ι') (g : ι' → ι'') (Q : combinatorial_structure_probabilistic_independence_bounds_2 p n ι) :
    free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n g (free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n f Q) = free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (g ∘ f) Q := by
  simp only [free_algebra_rename_map]
  exact rename_rename _ _ Q

theorem mul_witt_coeff_power_rename {ι : Type} (a b : MvPolynomial ι ℤ) : def_witt_coeff_power p n (a * b) = def_witt_coeff_power p n a * def_witt_coeff_power p n b := by
  simp only [def_witt_coeff_power, map_mul]

theorem sub_witt_coeff_power_rename {ι : Type} (a b : MvPolynomial ι ℤ) : def_witt_coeff_power p n (a - b) = def_witt_coeff_power p n a - def_witt_coeff_power p n b := by
  simp only [def_witt_coeff_power, map_sub]

theorem finset_sum_witt_coeff_power_rename {ι α : Type} (s : Finset α) (a : α → MvPolynomial ι ℤ) :
    def_witt_coeff_power p n (∑ i ∈ s, a i) = ∑ i ∈ s, def_witt_coeff_power p n (a i) := by
  simp only [def_witt_coeff_power, map_sum]

theorem one_in_filtered_module_at_zero {ι : Type} (ω : ι → ℝ) :
    (1 : combinatorial_structure_probabilistic_independence_bounds_2 p n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω 0)) 0

theorem product_in_valuation_ring_witt_valuation_ring_filtration {ι α : Type} (ω : ι → ℝ) (s : Finset α) (Q : α → combinatorial_structure_probabilistic_independence_bounds_2 p n ι) (γ : α → ℝ)
    (h : ∀ i ∈ s, Q i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (γ i)) :
    ∏ i ∈ s, Q i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_in_filtered_module_at_zero (p := p) (n := n) ω
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h b (Finset.mem_insert_self b s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem support_bound_in_weight_class (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (γ : ℝ) (g : MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (h : ∀ a ∈ g.support, (a.sum fun l m => (m : ℝ) * ω l) ≤ γ) :
    map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ := by
  classical
  rw [g.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [map_stab, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (ghost_witt_vector_identities.mem_ball_mono (h a ha) ?_)
  refine product_in_valuation_ring_witt_valuation_ring_filtration ω a.support _ _ fun l _ => ?_
  have hX := ghost_witt_vector_identities.variable_in_valuation_ball (p := p) hn ω l
  rw [map_stab, aeval_X] at hX
  exact pow_mem_valuation_set_graded_ideal_witt_constructions_2 hX (a l)

theorem flat_mul_mem_of_sum_le {ι : Type} (A : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (combinatorial_structure_probabilistic_independence_bounds_2 p n ι)) {a b c : ℝ} {x y : combinatorial_structure_probabilistic_independence_bounds_2 p n ι}
    (hx : x ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 a) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 b)
    (hab : a + b ≤ c) : x * y ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact Submodule.mul_le.2 (fun u hu v frame_derivative_formula => Submodule.mul_mem_mul hu
    (Submodule.mul_le.2 (fun u' hu' v' hv' => ghost_witt_vector_identities.mem_ball_mono hab (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hu' hv')) frame_derivative_formula)) h

theorem witt_function_monotone_in_k {ι κ : Type} {k k' : ℕ} (hk : k ≤ k') (r : tree_truncation_data p κ (combinatorial_structure_probabilistic_independence_bounds_2 p n ι)) :
    evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r ≤ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ => ghost_witt_vector_identities.mem_ball_mono (by exact_mod_cast hk) hQ)

theorem flat_algebraic_identity {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (M β P : A) (B L D : Φ → A)
    (μ Y R r : Φ → Ψ → A) (hD : ∀ f, D f = L f * P - ∑ ψ ∈ use f, μ f ψ * R f ψ)
    (hr : ∀ f, ∀ ψ ∈ use f, r f ψ = β * Y f ψ - B f * μ f ψ) :
    M * (∑ f, B f * L f) * P = M * ∑ f, B f * D f - ∑ f, ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
  have hf : ∀ f, M * (B f * L f) * P = M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
    intro f
    have hs : ∑ ψ ∈ use f, r f ψ * (M * R f ψ) =
        β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) - M * (B f * ∑ ψ ∈ use f, μ f ψ * R f ψ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ψ hψ => by rw [hr f ψ hψ]; ring
    rw [hs, hD]
    ring
  calc M * (∑ f, B f * L f) * P = ∑ f, M * (B f * L f) * P := by rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ f, (M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) + β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ)) :=
      Finset.sum_congr rfl fun f _ => hf f
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

end witt_coeff_power_rename

open witt_coeff_power_rename in
theorem polynomial_map_compatibility_implies_omega_membership : flat_implication_step := by
  intro cone_hypothesis F _ _ ι κ Φ Ψ _ p _ n k k' G W j c x u e τ γ t h hn hk ht hu0 he0 h_diag_bound equiv_witness h_extra_56 h_extra_11 h_left_kernel hh
  classical
  have from_membership : 1 ≤ k' := by omega
  have h0 := cone_hypothesis p n k ι (flat_variable_index_type ι Φ Ψ) κ _ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) c.ρ
    (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j) (x 0) (fun _ => Sum.inl (Sum.inl (x 0))) (fun _ => 1) τ γ
    (fun i => by simp only [Function.comp_apply, flat_polynomial_construction, flat_system_polynomials, rename_rename]) rfl rfl
  have h1 := cone_hypothesis p n k' (Ext ι Φ Ψ) (flat_variable_index_type ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) _ Sum.inl Sum.inl
    (flat_system_polynomials c.ρ c.Λ c.μ c.use) (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j) (Sum.inr (Sum.inl 0)) u e τ γ
    (fun i => rfl) hu0 he0
  dsimp only at h0 h1
  rw [ev_const_nat_index (Sum.inl ∘ Sum.inl)] at h0
  rw [ev_const_nat_index Sum.inl] at h1
  obtain ⟨h_rel_bound_3, -, total_degree_nonneg, -⟩ := h0
  obtain ⟨-, -, -, last_component_4⟩ := h1
  rw [h_diag_bound] at last_component_4
  have hb1 : ∀ a : flat_variable_index_type ι Φ Ψ, def_witt_coeff_power p n (X a) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : flat_variable_index_type ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 :=
    fun a => by rw [def_witt_coeff_power, map_X]; exact ghost_witt_vector_identities.variable_in_valuation_ball hn 1 a
  have witt_map_poly_in_submodule : ∀ a : flat_variable_index_type ι Φ Ψ, def_witt_coeff_power p n (X a) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : flat_variable_index_type ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (τ a) :=
    fun a => by rw [def_witt_coeff_power, map_X]; exact ghost_witt_vector_identities.variable_in_valuation_ball hn τ a
  have hΛ : ∀ f, def_witt_coeff_power p n (c.Λ f) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k ⊓
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (c.w l : ℝ)) (c.lam f) := by
    intro f
    obtain ⟨⟨total_coeff_degree, -, hw, -⟩, -, -⟩ := c.lead f
    refine Submodule.mem_inf.2 ⟨support_bound_in_weight_class hn _ _ _ fun a ha => ?_, support_bound_in_weight_class hn _ _ _ fun a ha => ?_⟩
    · have ha' := support_map_subset _ _ ha
      have e : (a.sum fun l m => (m : ℝ) * (1 : ι → ℝ) l) = ((a.sum fun _ m => m : ℕ) : ℝ) := by
        simp [Finsupp.sum]
      rw [e]
      exact_mod_cast (le_totalDegree ha').trans total_coeff_degree
    · have ha' := support_map_subset _ _ ha
      have hwa := hw (mem_support_iff.1 ha')
      have e : (a.sum fun l m => (m : ℝ) * (c.w l : ℝ)) = ((Finsupp.weight c.w a : ℕ) : ℝ) := by
        simp [Finsupp.weight_apply, Finsupp.sum]
      rw [e, hwa]
  have complexification_tensor_lift : ∀ f, def_witt_coeff_power p n (rename (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) (c.Λ f)) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : flat_variable_index_type ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := fun f => by
    rw [← rename_commute_witt_coeff_power_rename_3]
    exact total_degree_nonneg _ _ (Submodule.mem_inf.1 (hΛ f)).1
  have h_first_proj : ∀ f, def_witt_coeff_power p n (rename (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) (c.Λ f)) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : flat_variable_index_type ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (t * c.lam f) := fun f => by
    rw [← rename_commute_witt_coeff_power_rename_3]
    exact (filtration_scaling_compatibility_instance p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι (flat_variable_index_type ι Φ Ψ) n (Sum.inl ∘ Sum.inl) (fun l => (c.w l : ℝ)) τ t (c.lam f) ht
      (fun l => by rw [Function.comp_apply, equiv_witness, mul_comm])).1
      (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (hΛ f)).2)
  have sym_implies : def_witt_coeff_power p n (omega (Ψ := Ψ) c.Λ) = def_witt_coeff_power p n (X (.inl (.inr (.inl 1)))) *
      ∑ f, def_witt_coeff_power p n (X (.inr (.inr f))) * def_witt_coeff_power p n (rename (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) (c.Λ f)) := by
    rw [omega, mul_witt_coeff_power_rename, finset_sum_witt_coeff_power_rename]
    simp only [mul_witt_coeff_power_rename]
  have witt_map_in_graded_ideal : def_witt_coeff_power p n (omega (Ψ := Ψ) c.Λ) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : flat_variable_index_type ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * k + 2 : ℕ) := by
    rw [sym_implies]
    refine ghost_witt_vector_identities.mem_ball_mono ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hb1 _) (Submodule.sum_mem _ fun f _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hb1 _) (complexification_tensor_lift f)))
    push_cast
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have witt_map_in_submodule : def_witt_coeff_power p n (omega (Ψ := Ψ) c.Λ) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : flat_variable_index_type ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ ((W + 1) * t) := by
    rw [sym_implies]
    have log_height_bound : ∀ f, def_witt_coeff_power p n (X (.inr (.inr f))) * def_witt_coeff_power p n (rename (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) (c.Λ f)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : flat_variable_index_type ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (W * t) := fun f =>
      ghost_witt_vector_identities.mem_ball_mono (le_of_eq (by ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_witt_vector_identities.mem_ball_mono (h_left_kernel f) (witt_map_poly_in_submodule _)) (h_first_proj f))
    refine ghost_witt_vector_identities.mem_ball_mono (le_of_eq ?_) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_map_poly_in_submodule _) (Submodule.sum_mem _ fun f _ => log_height_bound f))
    rw [h_extra_56]
    ring
  refine ⟨Submodule.mem_inf.2 ⟨witt_map_in_graded_ideal, witt_map_in_submodule⟩, ?_⟩
  set T := evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' (fun i => symbol p n (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j i)) ⊔
    Witt_null_submodule_construction p n k' (fun i => map (Int.castRingHom (witt_vector_over_Zp p)) (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1
  have v_le_bound_expr : ∀ P, c.good_prime_condition p P → def_witt_coeff_power p n (omega (Ψ := Ψ) c.Λ) * free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
      (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) P ∈ T * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : flat_variable_index_type ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((k : ℝ) + 2) := by
    intro P hP
    obtain ⟨R, hN, poly_satisfies_exists, h_sign_order_bounds⟩ := flat_main_theorem_flatness_system_polynomials_and_solution_existence p n k k' G c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use
      (τ ∘ Sum.inl) t P hn hk ht (fun l => equiv_witness l) h_extra_56 (fun f ψ => h_extra_11 f ψ) hP.1 hP.2
    have hN1 := last_component_4 _ hN
    have free_alg_rename : free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl : Ext ι Φ Ψ → flat_variable_index_type ι Φ Ψ)
        (def_witt_coeff_power p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ c.use f, def_witt_coeff_power p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          cast_succ_2 p n (R f ψ)) =
        def_witt_coeff_power p n (X (.inl (.inr (.inl 1)))) * ∑ f, ∑ ψ ∈ c.use f,
          def_witt_coeff_power p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) *
            free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) (R f ψ) := by
      simp only [map_mul, map_sum, rename_commute_witt_coeff_power_rename_3, rename_X, ghost_witt_vector_identities.ghost_component_eq_witt_map_sum_inl, composition_witt_coeff_power_rename]
    have hD : ∀ f, free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ)
        (def_witt_coeff_power p n (c.Λ f) * P - ∑ ψ ∈ c.use f, def_witt_coeff_power p n (c.μ f ψ) * R f ψ) =
        def_witt_coeff_power p n (rename (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) (c.Λ f)) *
          free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) P -
        ∑ ψ ∈ c.use f, def_witt_coeff_power p n (rename (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) (c.μ f ψ)) *
          free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) (R f ψ) := by
      intro f
      simp only [map_sub, map_mul, map_sum, rename_commute_witt_coeff_power_rename_3]
    have hr : ∀ f, ∀ ψ ∈ c.use f, def_witt_coeff_power p n (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))) =
        def_witt_coeff_power p n (X (.inr (.inl 4))) * def_witt_coeff_power p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) -
          def_witt_coeff_power p n (X (.inr (.inr f))) * def_witt_coeff_power p n (rename (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) (c.μ f ψ)) := by
      intro f ψ hψ
      simp only [flat_polynomial_construction, if_pos hψ, sub_witt_coeff_power_rename, mul_witt_coeff_power_rename]
    rw [sym_implies, flat_algebraic_identity (c.use) _ _ _ _ _ _ _ _ _ (fun f ψ => def_witt_coeff_power p n (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))))
      hD hr, ← free_alg_rename]
    have h_height_bound_13 : evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (fun i => symbol p n (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j i)) ≤ T :=
      (witt_function_monotone_in_k (by omega) _).trans le_sup_left
    refine add_mem (sub_mem ?_ ?_) ?_
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ => ?_
      have hx := h_rel_bound_3 _ (poly_satisfies_exists f)
      have hx' : _ ∈ T * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : flat_variable_index_type ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k :=
        Submodule.mul_le.2 (fun a ha b hb => Submodule.mul_mem_mul (h_height_bound_13 ha) hb) hx
      rw [show ∀ a b d : combinatorial_structure_probabilistic_independence_bounds_2 p n (flat_variable_index_type ι Φ Ψ), a * (b * d) = d * (a * b) from fun a b d => by ring]
      exact flat_mul_mem_of_sum_le T hx' (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hb1 _) (hb1 _)) (by norm_num)
    · refine Submodule.sum_mem _ fun f _ => Submodule.sum_mem _ fun ψ hψ => ?_
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (ghost_witt_vector_identities.in_witt_filtration hn k' from_membership _ _)) ?_
      exact ghost_witt_vector_identities.mem_ball_mono (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hb1 _) (total_degree_nonneg _ _ (h_sign_order_bounds f ψ hψ)))
    · rw [mul_comm (def_witt_coeff_power p n (X (Sum.inr (Sum.inl 4)) : MvPolynomial (flat_variable_index_type ι Φ Ψ) ℤ))]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right hN1) (ghost_witt_vector_identities.mem_ball_mono (by
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        linarith) (hb1 _))
  have scaled_eval_bound_2 : map_stab p (fun _ : flat_variable_index_type ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) =
      free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) (map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename x h)) := by
    have hx : (![.inl (.inl (x 0)), .inl (.inl (x 1))] : Fin 2 → flat_variable_index_type ι Φ Ψ) = (Sum.inl ∘ Sum.inl) ∘ x := by
      funext i
      fin_cases i <;> rfl
    rw [rename_commute_witt_coeff_power_rename_2, rename_rename, hx]
  rw [scaled_eval_bound_2]
  suffices hS : ∀ y ∈ Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {P | c.good_prime_condition p P} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
      def_witt_coeff_power p n (omega (Ψ := Ψ) c.Λ) * free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) y ∈
        T * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : flat_variable_index_type ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * k + 2 : ℕ) from hS _ hh
  intro y hy
  refine Submodule.mul_induction_on hy (fun m hm q hq => ?_) (fun a b ha hb => by rw [map_add, mul_add]; exact add_mem ha hb)
  refine Submodule.span_induction (p := fun m _ => def_witt_coeff_power p n (omega (Ψ := Ψ) c.Λ) *
      free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl ∘ Sum.inl : ι → flat_variable_index_type ι Φ Ψ) (m * q) ∈
        T * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : flat_variable_index_type ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * k + 2 : ℕ))
    (fun P hP => ?_) (by simp) (fun a b _ _ ha hb => by rw [add_mul, map_add, mul_add]; exact add_mem ha hb)
    (fun r a _ ha => by rw [smul_mul_assoc, map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r ha) hm
  rw [map_mul, ← mul_assoc]
  exact flat_mul_mem_of_sum_le T (v_le_bound_expr P hP) (total_degree_nonneg _ _ hq) (by push_cast; linarith)

end bounded_height_framework.Flat
