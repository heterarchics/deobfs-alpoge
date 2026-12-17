import Proofs.flat_solution_system
import Proofs.witt_vector_eval_commute
import Proofs.filtration_scaling_compat
import Proofs.witt_vector_map_teichmuller
import Proofs.frobenius_coeff_reindex
import Proofs.eval_index_map_compat

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds

namespace ghost_witt_vector_identities

theorem flat_algebraic_identity {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (u M m a₀ P r₀ : A)
    (y B Λ s T : Φ → A) (Y C μ R r₁ r₂ : Φ → Ψ → A)
    (h₀ : r₀ = M * ∑ f, y f * Λ f - a₀ * u - ∑ f, B f * Λ f)
    (h₁ : ∀ f, ∀ ψ ∈ use f, r₁ f ψ = (1 + m * u) * Y f ψ - y f * μ f ψ)
    (h₂ : ∀ f, ∀ ψ ∈ use f, r₂ f ψ = B f * μ f ψ - C f ψ * u)
    (hT : ∀ f, T f = ∑ ψ ∈ use f, μ f ψ * R f ψ) (hs : ∀ f, s f = Λ f * P - T f) :
    M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ =
      u * (a₀ * P + ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ - m * M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) +
        (r₀ * P + ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ + ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) +
          ∑ f, (B f - M * y f) * s f) := by
  have e₂ : ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ =
      ∑ f, B f * T f - u * ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₂ f ψ hψ]; ring
  have e₀ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) = M * ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ => by ring
  have e₁ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ =
      (1 + m * u) * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ - ∑ f, y f * T f := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₁ f ψ hψ]; ring
  have e₃ : ∑ f, (B f - M * y f) * s f =
      (∑ f, B f * Λ f) * P - ∑ f, B f * T f - M * ((∑ f, y f * Λ f) * P) + M * ∑ f, y f * T f := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hs f]; ring
  rw [e₀, e₁, e₂, e₃, h₀]
  ring

theorem exists_sum_over_fintype {K A Ψ : Type} [Field K] [CommRing A] [Algebra K A] (s : Finset Ψ) (a : Ψ → A)
    (S : Ψ → Submodule K A) (x : A) (hx : x ∈ ⨆ ψ ∈ s, Submodule.span K {a ψ} * S ψ) :
    ∃ R : Ψ → A, (∀ ψ ∈ s, R ψ ∈ S ψ) ∧ ∑ ψ ∈ s, a ψ * R ψ = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    exact ⟨0, by simp, by simp [hx]⟩
  | insert b s hb ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
    obtain ⟨R, hR, rfl⟩ := ih z hz
    refine ⟨Function.update R b c, fun ψ hψ => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hψ with rfl | h
      · simpa using hc
      · rw [Function.update_of_ne (by rintro rfl; exact hb h)]
        exact hR ψ h
    · rw [Finset.sum_insert hb, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun ψ h => by rw [Function.update_of_ne (by rintro rfl; exact hb h)]

theorem ring_hom_ext_on_variables_shear_substitution_decomposition {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem map_X_coeff_formula (hn : 0 < n) {ι : Type} (l : ι) :
    map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) = X (σ := tree_node_tree_pullback_submodule (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [map_stab, aeval_X]
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos hn]

theorem evaluation_single_finsupp_shear_substitution_decomposition (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule (fun _ : ι => n)) (frame_derivative_formula : v.1.2 = 0) :
    degree_2 p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [degree_2, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [monomial_weight, nsmul_eq_mul, Nat.cast_pow, frame_derivative_formula, zero_add, Nat.add_sub_cancel]
  field_simp
  ring

theorem variable_in_valuation_ball (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (ω l) := by
  classical
  let v : tree_node_tree_pullback_submodule (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [map_X_coeff_formula hn]
  refine (mem_closed_sublevel_iff (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (evaluation_single_finsupp_shear_substitution_decomposition hn ω _ rfl).le

theorem mem_ball_mono {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : combinatorial_structure_probabilistic_independence_bounds_2 p n ι}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ' :=
  (mem_closed_sublevel_iff (p := p)).2 fun a ha => ((mem_closed_sublevel_iff (p := p)).1 hQ a ha).trans h

theorem ghost_component_eq_witt_map_sum_inl {ι Φ Ψ : Type} :
    cast_succ_2 p n (ι := ι) (Φ := Φ) (Ψ := Ψ) = free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Sum.inl := by
  refine algHom_ext fun v => ?_
  rw [cast_succ_2, ev_X_eq_phi, free_algebra_rename_map]
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos v.2]
  symm
  exact rename_X _ _

theorem ghost_component_commutes_with_rename {ι Φ Ψ : Type} (f : MvPolynomial ι ℤ) :
    cast_succ_2 p n (Φ := Φ) (Ψ := Ψ) (def_witt_coeff_power p n f) = def_witt_coeff_power p n (rename Sum.inl f) := by
  have h : (cast_succ_2 p n (Φ := Φ) (Ψ := Ψ)).toRingHom.comp
        ((map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).toRingHom.comp (map (Int.castRingHom _))) =
      ((map_stab p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).toRingHom.comp (map (Int.castRingHom _))).comp
        (rename Sum.inl).toRingHom := by
    refine ring_hom_ext_on_variables_shear_substitution_decomposition fun l => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X]
    rw [ghost_component_eq_witt_map_sum_inl]
    exact main_result_35 p _ _ _ n Sum.inl l
  exact RingHom.congr_fun h f

theorem symbol_as_eval_two {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (map (Int.castRingHom (witt_vector_over_Zp p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem equals_coeff_zero_pow {ι : Type} (f : MvPolynomial ι ℤ) :
    def_witt_coeff_power p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (combinatorial_structure_probabilistic_independence_bounds_2 p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (combinatorial_structure_probabilistic_independence_bounds_2 p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).toRingHom.comp (map (Int.castRingHom _)) =
      (iterateFrobenius (combinatorial_structure_probabilistic_independence_bounds_2 p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (Int.castRingHom _) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))) := by
    refine ring_hom_ext_on_variables_shear_substitution_decomposition fun l => ?_
    simp [map_stab, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, iterateFrobenius_def, WittVector.constantCoeff_apply, coe_eval₂Hom] at this
  exact this

theorem in_witt_filtration (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    def_witt_coeff_power p n (r j) ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : tree_node_tree_pullback_submodule (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have total_coeff_degree : degree_2 p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := evaluation_single_finsupp_shear_substitution_decomposition hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_closed_superlevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact total_coeff_degree.ge
  · refine (mem_closed_sublevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [total_coeff_degree]
    exact_mod_cast hk
  · rw [equals_coeff_zero_pow]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_X_eq_phi]
    rfl

end ghost_witt_vector_identities

open ghost_witt_vector_identities in
theorem flat_main_theorem_flatness_system_polynomials_and_solution_existence (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
    (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ)
    (mu : Φ → Ψ → ℕ) (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : combinatorial_structure_probabilistic_independence_bounds_2 p n ι) (hn : 0 < n)
    (hk : k + 3 ≤ k') (ht : 0 ≤ t) (equiv_witness : ∀ l, τ (.inl l) = w l * t) (h_extra_56 : τ (.inr (.inl 1)) = t)
    (h_extra_11 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t)
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) (exp_nilpotent_intertiner : ∀ f, compatible_extension p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) :
    ∃ R : Φ → Ψ → combinatorial_structure_probabilistic_independence_bounds_2 p n ι,
      def_witt_coeff_power p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, def_witt_coeff_power p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          cast_succ_2 p n (R f ψ) ∈
        Witt_null_submodule_construction p n k' (fun i => map (Int.castRingHom (witt_vector_over_Zp p)) (flat_system_polynomials ρ Λ μ use i)) (fun _ => .inr (.inl 0))
          (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
      (∀ f, def_witt_coeff_power p n (Λ f) * P - ∑ ψ ∈ use f, def_witt_coeff_power p n (μ f ψ) * R f ψ ∈ symbol_ideal_submodule p n k ρ) ∧
      ∀ f, ∀ ψ ∈ use f, R f ψ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
  classical
  have hR : ∀ f, ∃ R : Ψ → combinatorial_structure_probabilistic_independence_bounds_2 p n ι, (∀ ψ ∈ use f, R ψ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k ⊓
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (w l : ℝ)) (((E + lam f : ℕ) : ℝ) - mu f ψ)) ∧
      def_witt_coeff_power p n (Λ f) * P - ∑ ψ ∈ use f, def_witt_coeff_power p n (μ f ψ) * R ψ ∈ symbol_ideal_submodule p n k ρ := by
    intro f
    have h := exp_nilpotent_intertiner f
    unfold compatible_extension at h
    obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.1 h
    obtain ⟨R, quadratic_fourier_bound, rfl⟩ := exists_sum_over_fintype (use f) _ _ x hx
    exact ⟨R, quadratic_fourier_bound, by rw [← hxz, add_sub_cancel_left]; exact hz⟩
  choose R quadratic_fourier_bound poly_satisfies_exists using hR
  refine ⟨R, ?_, poly_satisfies_exists, fun f ψ hψ => (Submodule.mem_inf.1 (quadratic_fourier_bound f ψ hψ)).1⟩
  have from_membership : (k : ℝ) + 3 ≤ k' := by exact_mod_cast hk
  have hb1 : ∀ a : Ext ι Φ Ψ, def_witt_coeff_power p n (X a) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 :=
    fun a => by rw [def_witt_coeff_power, map_X]; exact variable_in_valuation_ball hn 1 a
  have witt_map_poly_in_submodule : ∀ a : Ext ι Φ Ψ, def_witt_coeff_power p n (X a) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (τ a) :=
    fun a => by rw [def_witt_coeff_power, map_X]; exact variable_in_valuation_ball hn τ a
  have h_filtration := (filtration_scaling_compatibility_instance p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι (Ext ι Φ Ψ) n Sum.inl 1 1 1 k zero_le_one (fun l => by simp)).1
  have submodule_graded_prop : ∀ x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
      cast_succ_2 p n (Φ := Φ) (Ψ := Ψ) x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := fun x hx => by
    have := h_filtration (Submodule.mem_map_of_mem hx)
    rw [one_mul] at this
    rw [ghost_component_eq_witt_map_sum_inl]
    exact this
  have h_intro_var_53 : ∀ f, ∀ ψ ∈ use f, cast_succ_2 p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k :=
    fun f ψ hψ => submodule_graded_prop _ (Submodule.mem_inf.1 (quadratic_fourier_bound f ψ hψ)).1
  have h_degree_bound_14 := submodule_graded_prop P hP
  have extend_fin_mem : ∀ f, ∀ ψ ∈ use f, cast_succ_2 p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (t * (((E + lam f : ℕ) : ℝ) - mu f ψ)) := fun f ψ hψ => by
    have := (filtration_scaling_compatibility_instance p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι (Ext ι Φ Ψ) n Sum.inl (fun l => (w l : ℝ)) τ t _ ht
      (fun l => by rw [equiv_witness, mul_comm])).1 (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (quadratic_fourier_bound f ψ hψ)).2)
    rw [ghost_component_eq_witt_map_sum_inl]
    exact this
  have hS : ∑ f, ∑ ψ ∈ use f, def_witt_coeff_power p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      cast_succ_2 p n (R f ψ) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 + k) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hb1 _) (h_intro_var_53 f ψ hψ)
  have jac_det_field : _ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k' : ℝ) := mem_ball_mono (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hb1 (Sum.inr (Sum.inl 1))) hS)
  have h_germ_lin_indep : ∑ f, ∑ ψ ∈ use f, def_witt_coeff_power p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      cast_succ_2 p n (R f ψ) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (G * t) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => mem_ball_mono (le_of_eq (by push_cast; ring))
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mem_ball_mono (h_extra_11 f ψ) (witt_map_poly_in_submodule _)) (extend_fin_mem f ψ hψ))
  have h_one_le_pow_2 := witt_map_poly_in_submodule (Sum.inr (Sum.inl 1))
  rw [h_extra_56] at h_one_le_pow_2
  have h_tau_2 : _ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (((G : ℝ) + 1) * t) :=
    mem_ball_mono (le_of_eq (by ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_one_le_pow_2 h_germ_lin_indep)
  have h_ideal_membership_5 : Witt_null_submodule_construction p n k' (fun i => map (Int.castRingHom (witt_vector_over_Zp p)) (flat_system_polynomials ρ Λ μ use i))
      (fun _ => (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ)) (fun _ => 1) τ (fun _ => ((G : ℝ) + 1) * t) 1 =
      null (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' (fun i => symbol p n (flat_system_polynomials ρ Λ μ use i)) τ
        (fun _ => ((G : ℝ) + 1) * t) (fun _ _ => def_witt_coeff_power p n (X (Sum.inr (Sum.inl 0)))) (0 + 1) := by
    simp only [Witt_null_submodule_construction, symbol_as_eval_two, def_witt_coeff_power, map_X, pow_one]
  rw [h_ideal_membership_5, null]
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨jac_det_field, h_tau_2⟩,
    (Submodule.mem_iInf _).2 fun _ => SetLike.le_def.1 (mul_le_mul' le_sup_left le_rfl) ?_⟩)
  have v_le_bound_expr := flat_algebraic_identity use (def_witt_coeff_power p n (X (Sum.inr (Sum.inl 0)))) (def_witt_coeff_power p n (X (Sum.inr (Sum.inl 1))))
    (def_witt_coeff_power p n (X (Sum.inr (Sum.inl 2)))) (def_witt_coeff_power p n (X (Sum.inr (Sum.inl 3))))
    (cast_succ_2 p n (Φ := Φ) (Ψ := Ψ) P) (def_witt_coeff_power p n (flat_system_polynomials ρ Λ μ use (Sum.inr (Sum.inl ()))))
    (fun f => def_witt_coeff_power p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))))
    (fun f => def_witt_coeff_power p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))))
    (fun f => def_witt_coeff_power p n (rename Sum.inl (Λ f)))
    (fun f => cast_succ_2 p n (Φ := Φ) (Ψ := Ψ) (def_witt_coeff_power p n (Λ f) * P - ∑ ψ ∈ use f, def_witt_coeff_power p n (μ f ψ) * R f ψ))
    (fun f => ∑ ψ ∈ use f, def_witt_coeff_power p n (rename Sum.inl (μ f ψ)) * cast_succ_2 p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => def_witt_coeff_power p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))))
    (fun f ψ => def_witt_coeff_power p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))))
    (fun f ψ => def_witt_coeff_power p n (rename Sum.inl (μ f ψ)))
    (fun f ψ => cast_succ_2 p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => def_witt_coeff_power p n (flat_system_polynomials ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, false)))))
    (fun f ψ => def_witt_coeff_power p n (flat_system_polynomials ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, true)))))
    (by simp [flat_system_polynomials, def_witt_coeff_power]) (fun f ψ hψ => by simp [flat_system_polynomials, hψ, def_witt_coeff_power])
    (fun f ψ hψ => by simp [flat_system_polynomials, hψ, def_witt_coeff_power]) (fun _ => rfl)
    (fun f => by simp only [map_sub, map_mul, map_sum, ghost_component_commutes_with_rename])
  beta_reduce at v_le_bound_expr
  rw [v_le_bound_expr]
  have hrel : ∀ j, def_witt_coeff_power p n (flat_system_polynomials ρ Λ μ use j) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' (fun i => symbol p n (flat_system_polynomials ρ Λ μ use i)) :=
    fun j => in_witt_filtration hn k' (by omega) _ j
  have hN : ∀ {x y : combinatorial_structure_probabilistic_independence_bounds_2 p n (Ext ι Φ Ψ)}, x ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' (fun i => symbol p n (flat_system_polynomials ρ Λ μ use i)) →
      y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k' : ℝ) →
      x * y ∈ (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {def_witt_coeff_power p n (X (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ))} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' (fun i => symbol p n (flat_system_polynomials ρ Λ μ use i))) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k' : ℝ) :=
    fun hx hy => Submodule.mul_mem_mul (Submodule.mem_sup_right hx) hy
  have hW : def_witt_coeff_power p n (X (Sum.inr (Sum.inl 3))) * cast_succ_2 p n (Φ := Φ) (Ψ := Ψ) P +
      ∑ f, ∑ ψ ∈ use f, def_witt_coeff_power p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))) * cast_succ_2 p n (R f ψ) -
      def_witt_coeff_power p n (X (Sum.inr (Sum.inl 2))) * def_witt_coeff_power p n (X (Sum.inr (Sum.inl 1))) *
        ∑ f, ∑ ψ ∈ use f, def_witt_coeff_power p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))) * cast_succ_2 p n (R f ψ) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k' : ℝ) :=
    sub_mem (add_mem (mem_ball_mono (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hb1 _) h_degree_bound_14))
      (sum_mem fun f _ => sum_mem fun ψ hψ => mem_ball_mono (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hb1 _) (h_intro_var_53 f ψ hψ))))
      (mem_ball_mono (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hb1 _) (hb1 _)) hS))
  have aeval_root_zero : ∀ i, (fun i => symbol p n (flat_system_polynomials ρ Λ μ use i)) (Sum.inl i) =
      WittVector.map (free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl : ι → Ext ι Φ Ψ)).toRingHom (symbol p n (ρ i)) := fun i => by
    show symbol p n (rename Sum.inl (ρ i)) = _
    rw [symbol_as_eval_two, symbol_as_eval_two, map_rename, eval2_rename_witt_vector_compatibility_filtration_height_bounds_3]
  have h_k_g_snd := filtration_under_index_map_theorem filtration_scaling_compatibility_instance evaluation_index_map_compatibility_filtration_height_bounds_2 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι (Ext ι Φ Ψ) κ _ n k k' Sum.inl Sum.inl
    (fun i => symbol p n (ρ i)) (fun i => symbol p n (flat_system_polynomials ρ Λ μ use i)) (by omega) aeval_root_zero
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ f, cast_succ_2 p n (Φ := Φ) (Ψ := Ψ) (def_witt_coeff_power p n (Λ f) * P - ∑ ψ ∈ use f, def_witt_coeff_power p n (μ f ψ) * R f ψ) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' (fun i => symbol p n (flat_system_polynomials ρ Λ μ use i)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((1 : ℝ) * k) := fun f => by
    rw [ghost_component_eq_witt_map_sum_inl]
    have := Submodule.mem_map_of_mem (f := (free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl : ι → Ext ι Φ Ψ)).toLinearMap) (poly_satisfies_exists f)
    rw [symbol_ideal_submodule, Submodule.map_mul] at this
    exact SetLike.le_def.1 (mul_le_mul' h_k_g_snd h_filtration) this
  have weight_le_submodule_graded : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((1 : ℝ) * k) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 2 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k' : ℝ) :=
    Submodule.mul_le.2 fun a ha b hb => mem_ball_mono (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hb)
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) hW) ?_
  refine add_mem (add_mem (add_mem (hN (hrel _) (mem_ball_mono (by linarith) h_degree_bound_14)) ?_) ?_) (sum_mem fun f _ => ?_)
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (mem_ball_mono (by linarith) (h_intro_var_53 f ψ hψ))
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (mem_ball_mono (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hb1 _) (h_intro_var_53 f ψ hψ)))
  · rw [show ∀ a b : combinatorial_structure_probabilistic_independence_bounds_2 p n (Ext ι Φ Ψ), a * b = b * a from fun a b => mul_comm a b]
    have h2 : def_witt_coeff_power p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))) - def_witt_coeff_power p n (X (Sum.inr (Sum.inl 1))) *
        def_witt_coeff_power p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 2 :=
      sub_mem (mem_ball_mono (by norm_num) (hb1 _)) (mem_ball_mono (by norm_num) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hb1 _) (hb1 _)))
    have h3 := Submodule.mul_mem_mul (aeval_homogeneous_scaling_span_integrality_transcendence f) h2
    rw [mul_assoc] at h3
    exact SetLike.le_def.1 (mul_le_mul' le_sup_right le_rfl) (SetLike.le_def.1 (mul_le_mul' le_rfl weight_le_submodule_graded) h3)

theorem flat_instance_flatness_system_polynomials_and_solution_existence_3 : ghost_witt_vector_identities := by
  intro p _ n k k' G E ι κ Φ Ψ _ w ρ Λ lam μ mu use τ t P hn hk ht equiv_witness h_extra_56 h_extra_11 hP exp_nilpotent_intertiner
  obtain ⟨R, h₁, h₂, -⟩ := flat_main_theorem_flatness_system_polynomials_and_solution_existence p n k k' G E ι κ Φ Ψ w ρ Λ lam μ mu use τ t P hn hk ht equiv_witness h_extra_56 h_extra_11 hP exp_nilpotent_intertiner
  exact ⟨R, h₁, h₂⟩

end bounded_height_framework.Flat
