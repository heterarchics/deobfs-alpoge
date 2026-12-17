import Proofs.filtration_null_space

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private lemma weighted_sum_map_domain_scaling (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : tree_node_tree_pullback_submodule (fun _ : ι => n) → tree_node_tree_pullback_submodule (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : spanning_communicator_condition fun _ : ι => n) :
    degree_2 p ω' (a.mapDomain e) = c * degree_2 p ω a := by
  unfold degree_2
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [adjugate_times_eval, he, hω, nsmul_eq_mul]
  ring

private lemma support_rename_preimage {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem filtration_scaling_compatibility_instance : filtration_scaling_compatibility := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := support_rename_preimage _ G hd
    have h : degree_2 p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (weighted_sum_map_domain_scaling p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := support_rename_preimage _ G hd
    have h : γ ≤ degree_2 p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (weighted_sum_map_domain_scaling p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2.filtration_height_bounds
