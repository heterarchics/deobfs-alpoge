module
public import Proofs.weighted_homogeneous_substitution

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Fintype

namespace auxiliary_statement
open fourth_implication

theorem weighted_homogeneous_total_degree_bound_weighted_degree_witt_discriminant {σ R : Type} [CommSemiring R] {w : σ → ℕ} (hw : ∀ i, 1 ≤ w i) {P : MvPolynomial σ R}
    {D : ℕ} (hP : P.IsWeightedHomogeneous w D) : P.totalDegree ≤ D := by
  classical
  refine Finset.sup_le fun c hc => ?_
  rw [← hP (MvPolynomial.mem_support_iff.1 hc), Finsupp.weight_apply]
  simp only [Finsupp.sum]
  exact Finset.sum_le_sum fun i _ => by simpa using Nat.le_mul_of_pos_right (c i) (hw i)

theorem coeff_zero_aeval_commutes {p : ℕ} [Fact p.Prime] {σ S : Type} [CommRing S] (Y : σ → WittVector p S)
    (G : MvPolynomial σ ℤ) : (aeval Y G).coeff 0 = aeval (fun l => (Y l).coeff 0) G := by
  induction G using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
    exact map_intCast (WittVector.constantCoeff (p := p) (R := S)) c
  | add f g hf hg => rw [map_add, WittVector.add_coeff_zero, hf, hg, map_add]
  | mul_X f l hf => rw [map_mul, WittVector.mul_coeff_zero, hf, map_mul, aeval_X, aeval_X]

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

theorem discriminant_unit_and_root_condition {s ρ n m : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : hilbert_irreducibility_data s ρ w θ u v n) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (Y : tree_truncation_data p ((π.span_set m).θ ⊕ (π.span_set m).η) S) (hY : (π.span_set m).cone_good_point Y) :
    π.F.eval₂ (aeval (R := ℤ) fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0).toRingHom
        ((Y (Sum.inr ())).coeff 0) = 0 ∧
      IsUnit (aeval (fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0) π.Δ) ∧
      IsUnit ((Polynomial.derivative π.F).eval₂
        (aeval (R := ℤ) fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0).toRingHom ((Y (Sum.inr ())).coeff 0)) := by
  have hl : (fun l => (Y l).coeff 0) = Sum.elim (fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0)
      fun _ : Unit => (Y (Sum.inr ())).coeff 0 := by
    funext l; rcases l with k | ⟨⟩ <;> rfl
  obtain ⟨h1, c, h2⟩ := hY
  have e1 := congrArg (fun z : WittVector p S => z.coeff 0) (h1 (substitute_var_to_new_variable π.F) (Ideal.subset_span rfl))
  simp only [WittVector.zero_coeff] at e1
  erw [coeff_zero_aeval_commutes, hl, substitute_eval_commutes] at e1
  erw [coeff_zero_aeval_commutes, hl] at h2
  change IsUnit (aeval _ (rename Sum.inl π.Δ * substitute_var_to_new_variable (Polynomial.derivative π.F))) at h2
  erw [map_mul, aeval_rename, substitute_eval_commutes, Sum.elim_comp_inl, IsUnit.mul_iff] at h2
  exact ⟨e1, h2⟩

end auxiliary_statement

open auxiliary_statement fourth_implication in
public theorem auxiliary_cone_witt_vector_condition : auxiliary_statement := by
  intro ι α β γ K _ _ _ _ _ s ρ b n m p₀ w θ u v π ha hm h_intro_8 d p _ hp x hx
  dsimp only at hp
  obtain ⟨a₀, ha₀⟩ := ha
  obtain ⟨i₀, j₀, existence_special_eigenvector⟩ := π.point
  have hwt := π.ne_zero.1
  have hsub : (π.F.natDegree - 1) * π.wt ≤ π.F.natDegree * π.wt := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hp' : p₀ < p := by omega
  have hd := fun j => discriminant_unit_and_root_condition π (x j) (hx j)
  let e : Option (Fin (n + 2)) → tree_node_tree_pullback_submodule (π.span_set m).depth := fun o =>
    o.elim ⟨(Sum.inr (), 0), by exact Nat.one_pos⟩ fun k => ⟨(Sum.inl k, 0), by exact Nat.zero_lt_two⟩
  have he : Function.Injective e := by
    intro o o' h
    have h' := congrArg (fun v : tree_node_tree_pullback_submodule (π.span_set m).depth => v.1.1) h
    rcases o with _ | k <;> rcases o' with _ | k' <;> simp only [e, Option.elim] at h' <;>
      first | rfl | exact absurd h' (by simp) | exact congrArg some (Sum.inl_injective h')
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (Y : tree_truncation_data p ((π.span_set m).θ ⊕ (π.span_set m).η) S)
      (Q : MvPolynomial (Option (Fin (n + 2))) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ Y (rename e Q) =
        aeval (fun o => o.elim ((Y (Sum.inr ())).coeff 0) fun k => (Y (Sum.inl k)).coeff 0) Q := by
    intro S _ _ Y Q
    show aeval _ (rename e Q) = _
    rw [aeval_rename]
    exact congrArg (fun g => aeval g Q) (funext fun o => by rcases o with _ | k <;> rfl)
  let D : Fin d → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ := fun j => (hd j).2.1.unit
  let z : Fin d → ι → probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun j i => ((D j)⁻¹ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ).1 *
    (π.num (some i)).eval₂ (aeval (R := ℤ) fun k : Fin (n + 2) => (x j (Sum.inl k)).coeff 0).toRingHom
      ((x j (Sum.inr ())).coeff 0)
  have hpj := fun j => existence_special_eigenvector (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun k : Fin (n + 2) => (x j (Sum.inl k)).coeff 0)
    ((x j (Sum.inr ())).coeff 0) (D j) (hd j).2.1.unit_spec.symm (hd j).1
  have hz : ∀ j, val_in_adjoin w (z j) := fun j => (hpj j).1
  obtain ⟨c, hc, hP⟩ := h_intro_8 p hp' d m z i₀ hz
  choose P sup_tangent_det_pos h_fixed_2 using hP
  refine ⟨fun f : γ × α => rename e (P f.1 f.2), fun f => ⟨?_, ?_, ?_⟩, fun j => ⟨(j₀, a₀), ?_⟩,
    fun S _ _ Y hY => ⟨fun f f' => ?_, fun f τ hτ => ?_⟩⟩
  · have := rename_preserves_weighted_homogeneity_graded_kernel_cone_2 he
      (w' := fun v : tree_node_tree_pullback_submodule (π.span_set m).depth => (π.span_set m).action_2 v.1.1 * p ^ v.1.2)
      (fun o => by
        rcases o with _ | k
        · show (π.span_set m).action_2 (Sum.inr ()) * p ^ 0 = π.wt
          rw [pow_zero, mul_one]; rfl
        · show (π.span_set m).action_2 (Sum.inl k) * p ^ 0 = 1
          rw [pow_zero, mul_one]; rfl) (sup_tangent_det_pos f.1 f.2)
    rw [show p * m + (b * m + (π.F.natDegree - 1) * π.wt) = (p + b) * m + (π.F.natDegree - 1) * π.wt by ring]
    exact this
  · refine (totalDegree_rename_le _ _).trans ((weighted_homogeneous_total_degree_bound_weighted_degree_witt_discriminant (w := fun o => o.elim π.wt fun _ => 1)
      (fun o => by rcases o with _ | k <;> simp <;> omega) (sup_tangent_det_pos f.1 f.2)).trans ?_)
    have : b * m + (π.F.natDegree - 1) * π.wt < p := by omega
    calc (p + b) * m + (π.F.natDegree - 1) * π.wt = p * m + (b * m + (π.F.natDegree - 1) * π.wt) := by ring
      _ ≤ p * m + p := by omega
      _ = p * (m + 1) := by ring
  · have h0 := rename_preserves_weighted_homogeneity_graded_kernel_cone_2 he (w := fun _ => 0)
      (w' := fun v : tree_node_tree_pullback_submodule (π.span_set m).depth => v.1.2) (fun o => by rcases o with _ | k <;> rfl)
      (P := P f.1 f.2) (D := 0) (fun c _ => by simp [Finsupp.weight_apply])
    unfold weightedTotalDegree
    exact Finset.sup_le fun c hc => (h0 (MvPolynomial.mem_support_iff.1 hc)).le.trans zero_le_one
  · show ev _ _ (x j) (rename e (P j₀ a₀)) ≠ 0
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    have h := h_fixed_2 j₀ a₀ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun k : Fin (n + 2) => (x j (Sum.inl k)).coeff 0)
      ((x j (Sum.inr ())).coeff 0) (D j) (hd j).2.1.unit_spec.symm (hd j).1
    dsimp only at h
    rw [h]
    have hu := (hpj j).2.1
    dsimp only at hu
    have hθ : z j (θ a₀) = 1 := by
      have := hz j (X (θ a₀) - 1) (by simp [ha₀])
      simpa [sub_eq_zero] using this
    obtain ⟨h12, h3⟩ := IsUnit.mul_iff.1 hu
    obtain ⟨h1, h2⟩ := IsUnit.mul_iff.1 h12
    refine mul_ne_zero (hd j).2.2.ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc j)
      (pow_ne_zero _ (mul_ne_zero h3.ne_zero fun h0 => one_ne_zero (hθ.symm.trans h0))))
      (pow_ne_zero _ h2.ne_zero)) (pow_ne_zero _ h1.ne_zero)))
  · obtain ⟨hF, hΔ, -⟩ := discriminant_unit_and_root_condition π Y hY
    have hl : (fun l => (Y l).coeff 0) = Sum.elim (fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0)
        fun _ : Unit => (Y (Sum.inr ())).coeff 0 := by
      funext l; rcases l with k | ⟨⟩ <;> rfl
    have hW : ∀ g : γ × α, (aeval Y ((π.span_set m).W g)).coeff 0 =
        ((π.num (some (v g.1))).eval₂ (aeval (R := ℤ) fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0).toRingHom
            ((Y (Sum.inr ())).coeff 0) *
          (π.num (some (θ g.2))).eval₂ (aeval (R := ℤ) fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0).toRingHom
            ((Y (Sum.inr ())).coeff 0)) ^ m := by
      intro g
      erw [coeff_zero_aeval_commutes, hl]
      change aeval _ ((substitute_var_to_new_variable (π.num (some (v g.1))) * substitute_var_to_new_variable (π.num (some (θ g.2)))) ^ m) = _
      erw [map_pow, map_mul, substitute_eval_commutes, substitute_eval_commutes]
    show _ * ev _ _ Y (rename e (P f.1 f.2)) = _ * ev _ _ Y (rename e (P f'.1 f'.2))
    have h1 := h_fixed_2 f.1 f.2 S _ _ hΔ.unit hΔ.unit_spec.symm hF
    have h2 := h_fixed_2 f'.1 f'.2 S _ _ hΔ.unit hΔ.unit_spec.symm hF
    dsimp only at h1 h2
    rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2, h1, h2]
    erw [hW f', hW f]
    ring
  · show ev _ _ _ (rename e (P f.1 f.2)) = ev _ _ Y (rename e (P f.1 f.2))
    rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2]
    have house_pow_le_pow_house : ∀ k : ℕ, (τ ^ k).coeff 0 = 1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, hτ, one_mul]
    simp only [WittVector.mul_coeff_zero, house_pow_le_pow_house, one_mul]

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
