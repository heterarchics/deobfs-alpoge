import Proofs.spanning_set_filtration
import Proofs.frobenius_transfer_monomial

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.valuation_power_bounds_2
open Submodule
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (p_basis_structure exterior_clifford_module_structure existence_of_constant_main matrix_patch)
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.artin_schreier_derivation_map (prod_le_of_mem mem_prod_of_mem span_k_to_span_omega_span)
section
variable {Ω R L σ τ I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] [Fintype I] [DecidableEq I] {p : ℕ} {t : σ → Ω} {C₀ : Ω →+ Ω} {C : L →+ L}
theorem polynomial_expansion_identity_valuation_power_bounds_5 (h₀ : p_basis_structure p t C₀) {y : τ → R} {C' : R →+ R} {ι : I → R →ₐ[Ω] L} (hR : p_basis_structure p (Sum.elim (algebraMap Ω R ∘ t) y) C')
    (hL : p_basis_structure p (Sum.elim (algebraMap Ω L ∘ t) fun i : I × τ => ι i.1 (y i.2)) C) :
    ∃ (w : Ω → (I → σ ⊕ τ → Fin p) → Ω) (u : (σ ⊕ τ → Fin p) → Ω), ∀ c (g : I → R),
      C (c • ∏ i, ι i (g i)) = ∑ Γ, w c Γ • ∏ i, ι i (C' (u (Γ i) • g i)) := by
  refine ⟨fun c Γ => if ∀ i : I × τ, (Γ i.1 (.inr i.2)).1 + 1 = p then C₀ (c * ∏ i, ∏ l, t l ^ (Γ i (.inl l)).1) else 0,
    fun γ => ∏ l, t l ^ (γ (.inl l)).rev.1, fun c g => ?_⟩
  choose h e using fun i => hR.gen (g i)
  have : ∏ i, ι i (g i) = ∑ Γ : I → σ ⊕ τ → Fin p, (∏ i, ι i (h i (Γ i))) ^ p * ((∏ i, ∏ l, t l ^ (Γ i (.inl l)).1) •
      ∏ i : I × τ, ι i.1 (y i.2) ^ (Γ i.1 (.inr i.2)).1) := by
    simp only [e, map_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    simp [Fintype.prod_sum_type, Fintype.prod_prod_type, Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [this, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  rw [← mul_smul_comm, smul_smul, hL.lin, matrix_patch h₀ hL _ fun i => Γ i.1 (.inr i.2)]
  beta_reduce
  split_ifs with q
  · rw [mul_comm, Algebra.smul_def]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => congrArg _ ?_)
    have : ∀ l, (Γ i (.inr l)).rev.1 = 0 := fun l => by have := q (i, l); simp only [Fin.val_rev] at *; omega
    rw [← hR.basis_enum (h i) (Γ i), ← e i, Algebra.smul_def]
    simp [Fintype.prod_sum_type, this, -Fin.val_rev]
  · simp
end
theorem pow_prod_in_submodule_power {k L ι : Type} [Field k] [Field L] [Algebra k L] [Fintype ι] {T : Submodule k L} (o : 1 ∈ T) {t : ι → L} (h : ∀ i, t i ∈ T)
    {p : ℕ} (γ : ι → Fin p) : ∏ i, t i ^ (γ i).1 ∈ T ^ (Fintype.card ι * (p - 1)) := by
  rw [pow_mul', ← Finset.card_univ, ← Finset.prod_const]
  refine mem_prod_of_mem fun i => ?_
  have := mul_mem_mul (pow_mem_pow T (h i) (γ i).1) (pow_mem_pow T o (p - 1 - (γ i).1))
  rwa [one_pow, mul_one, ← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (γ i).2)] at this
theorem product_submodule_span_main : derivation_approximation_framework.product_submodule_span_condition := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ f hR Θ F r1 L I _ _ _ _ _ _ ι C' morphism_evaluation_at_points
  have hC : p_basis_structure p (Sum.elim (algebraMap Ω L ∘ t) fun i : I × κ => ι i.1 (y i.2)) C' := morphism_evaluation_at_points
  obtain ⟨C₀, h₀⟩ := existence_of_constant_main p k Ω _ _ _ hp f₀
  obtain ⟨w, u, st⟩ := polynomial_expansion_identity_valuation_power_bounds_5 h₀ hR hC
  have one : ∏ i, Θ.map (ι i).toLinearMap ≤ exterior_clifford_module_structure C' (∏ i, F.map (ι i).toLinearMap) := prod_le_of_mem fun g hg c => by
    choose g' m' e' using hg
    obtain rfl := funext e'
    change C' (c • ∏ i, ι i (g' i)) ∈ _
    rw [st]
    exact sum_mem fun Γ _ => smul_mem _ _ (mem_prod_of_mem fun i => mem_map_of_mem (r1 _ (smul_mem _ _ (m' i))))
  have one' : ∀ x ∈ ∏ i, Θ.map (ι i).toLinearMap, C' x ∈ ∏ i, F.map (ι i).toLinearMap := fun x hx => by
    have : C' ((1 : Ω) • x) ∈ _ := one hx 1
    rwa [one_smul] at this
  refine ⟨one', fun G r2 sc_from_growth => ?_⟩
  obtain ⟨T, eT⟩ : ∃ T, T = span k (insert 1 (Set.range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  rw [← eT]
  have filter_bilinear_form_step : transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.artin_schreier_derivation_map.card_product_bound_T Ω G = ∏ i, Θ.map (ι i).toLinearMap := sc_from_growth
  have subspace_family_trivial : transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.artin_schreier_derivation_map.card_product_bound_T Ω T = 1 := by
    rw [eT, span_k_to_span_omega_span]
    refine le_antisymm (span_le.2 ?_) (one_le.2 (subset_span (.inl rfl)))
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [one_le.1 le_rfl, mem_one.2 ⟨_, rfl⟩]
  refine le_antisymm (span_le.2 ?_) (prod_le_of_mem fun g hg => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have : x ∈ transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.artin_schreier_derivation_map.card_product_bound_T Ω (T ^ (Fintype.card τ * (p - 1)) * G) := subset_span hx
    rw [map_mul, map_pow, subspace_family_trivial, one_pow, one_mul, filter_bilinear_form_step] at this
    exact one' x this
  choose h mul_height_exp_bound_algebraic_dependence_transfer_3 algebra_extension_property_valuation_approximation_main using hg
  obtain rfl := funext algebra_extension_property_valuation_approximation_main
  choose g entropy_bound_m eg using fun i => r2 _ (mul_height_exp_bound_algebraic_dependence_transfer_3 i)
  have lo : transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.artin_schreier_derivation_map.card_product_bound_T Ω G ≤ exterior_clifford_module_structure C' (span Ω (C' '' (T ^ (Fintype.card τ * (p - 1)) * G :))) := span_le.2 fun x hx c => by
    obtain ⟨v, rfl⟩ := h₀.gen c
    simp only [Algebra.smul_def, map_sum, Finset.sum_mul, map_mul, map_pow, map_prod, mul_assoc, hC.lin]
    refine sum_mem fun γ _ => Algebra.smul_def (v γ) (C' _) ▸ smul_mem _ _ (subset_span ⟨_, mul_mem_mul ?_ hx, rfl⟩)
    exact pow_prod_in_submodule_power (T := T) (t := fun i => algebraMap Ω L (t i)) (eT ▸ subset_span (.inl rfl)) (fun i => eT ▸ subset_span (.inr ⟨i, rfl⟩)) γ
  have p0 := hp.pos
  have nat_index_eq := lo (filter_bilinear_form_step ▸ mem_prod_of_mem fun i => mem_map_of_mem (entropy_bound_m i)) (∏ i, t i ^ (p - 1))
  have pair_two_eq_add := st (∏ i, t i ^ (p - 1)) fun i => h i ^ p * ∏ l, y l ^ (p - 1)
  have pair_three_eq_mul := matrix_patch h₀ hC (∏ i, t i ^ (p - 1)) fun _ => ⟨p - 1, by omega⟩
  rw [if_pos fun _ => Nat.sub_add_cancel p0, (h₀.mon fun _ => ⟨p - 1, by omega⟩).trans (if_pos fun _ => Nat.sub_add_cancel p0), map_one,
    Fintype.prod_prod_type] at pair_three_eq_mul
  simp only [← mul_smul_comm, hR.lin, mul_comm (h _), ← eg, ← st] at pair_two_eq_add
  simp only [map_mul, map_pow, map_prod, Finset.prod_mul_distrib] at pair_two_eq_add
  rw [Finset.prod_pow _ p, ← mul_smul_comm, hC.lin, pair_three_eq_mul, mul_one] at pair_two_eq_add
  exact pair_two_eq_add ▸ nat_index_eq
end derivation_approximation_framework.valuation_power_bounds_2
