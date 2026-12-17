module
public import Proofs.jacobian_hilbert_irreducibility
public import Proofs.cone_witt_existence
public import Proofs.cone_height_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Fintype

def substitute_var_to_new_variable {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : MvPolynomial (σ ⊕ Unit) ℤ :=
  q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr ()))

def weighted_degree_sum_type (σ : Type) (wt : ℕ) : σ ⊕ Unit → ℕ := Sum.elim (fun _ => 1) fun _ => wt


namespace fourth_implication

theorem substitute_eval_commutes {σ S : Type} [CommRing S] (q : Polynomial (MvPolynomial σ ℤ)) (t : σ → S) (y : S) :
    aeval (Sum.elim t fun _ => y) (substitute_var_to_new_variable q) = q.eval₂ (aeval (R := ℤ) t).toRingHom y := by
  rw [substitute_var_to_new_variable, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · ext <;> simp
  · simp

theorem derivative_of_substitution_weighted_homogeneous_substitution {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) :
    pderiv (Sum.inr ()) (substitute_var_to_new_variable q) = substitute_var_to_new_variable (Polynomial.derivative q) := by
  have h0 : ∀ a : MvPolynomial σ ℤ, pderiv (Sum.inr ()) (rename Sum.inl a : MvPolynomial (σ ⊕ Unit) ℤ) = 0 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, pderiv_X]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [substitute_var_to_new_variable, Polynomial.eval₂_add, Polynomial.derivative_add, map_add] at *; rw [hp, hq]
  | monomial k a =>
    simp only [substitute_var_to_new_variable, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, h0, pderiv_X_self]
    cases k with
    | zero => simpa using h0 a
    | succ k =>
      simp [Polynomial.eval₂_monomial, h0, Polynomial.derivative_monomial]
      ring

theorem rename_preserves_weighted_homogeneity_graded_kernel_cone_2 {σ τ R : Type} [CommSemiring R] {e : σ → τ} (he : Function.Injective e)
    {w : σ → ℕ} {w' : τ → ℕ} (hw : ∀ i, w' (e i) = w i) {P : MvPolynomial σ R} {D : ℕ}
    (hP : P.IsWeightedHomogeneous w D) : (rename e P).IsWeightedHomogeneous w' D := by
  classical
  intro c hc
  rw [← MvPolynomial.mem_support_iff, support_rename_of_injective he, Finset.mem_image] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  rw [← hP (MvPolynomial.mem_support_iff.1 hc')]
  simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index, hw, add_mul]

theorem substituted_polynomial_weighted_homogeneous {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {wt D : ℕ}
    (hq : ∀ i, q.coeff i = 0 ∨ ∃ d, d + i * wt = D ∧ (q.coeff i).IsHomogeneous d) :
    (substitute_var_to_new_variable q).IsWeightedHomogeneous (weighted_degree_sum_type σ wt) D := by
  rw [substitute_var_to_new_variable, Polynomial.eval₂_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rcases hq i with h | ⟨d, hd, h⟩
  · simp [h, isWeightedHomogeneous_zero]
  · rw [← hd]
    refine (rename_preserves_weighted_homogeneity_graded_kernel_cone_2 Sum.inl_injective (w' := weighted_degree_sum_type σ wt) (fun _ => rfl) h).mul ?_
    have := (isWeightedHomogeneous_X (R := ℤ) (weighted_degree_sum_type σ wt) (Sum.inr ())).pow i
    simpa [weighted_degree_sum_type, mul_comm] using this

theorem weighted_component_in_ideal {σ : Type} {w : σ → ℕ} {F : MvPolynomial σ ℤ} {D : ℕ}
    (hF : F.IsWeightedHomogeneous w D) {G : MvPolynomial σ ℤ} (hG : G ∈ Ideal.span {F}) (m : ℕ) :
    weightedHomogeneousComponent w m G ∈ Ideal.span {F} := by
  classical
  obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton'.1 hG
  clear hG
  induction H using MvPolynomial.induction_on' with
  | monomial d c =>
    have h := (isWeightedHomogeneous_monomial w d c rfl).mul hF
    rw [weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h)]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact zero_mem _
  | add p q hp hq => rw [add_mul, map_add]; exact add_mem hp hq

end fourth_implication

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

namespace fourth_implication
variable {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : hilbert_irreducibility_data s ρ w θ u v n)

theorem f_is_weighted_homogeneous :
    (substitute_var_to_new_variable π.F).IsWeightedHomogeneous (weighted_degree_sum_type _ π.wt) (π.F.natDegree * π.wt) := by
  refine substituted_polynomial_weighted_homogeneous fun i => ?_
  by_cases hi : i ≤ π.F.natDegree
  · exact Or.inr ⟨_, by rw [← add_mul, Nat.sub_add_cancel hi], π.homogeneous.2.1 i hi⟩
  · exact Or.inl (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

theorem derivative_f_is_weighted_homogeneous :
    (substitute_var_to_new_variable (Polynomial.derivative π.F)).IsWeightedHomogeneous (weighted_degree_sum_type _ π.wt)
      ((π.F.natDegree - 1) * π.wt) := by
  refine substituted_polynomial_weighted_homogeneous fun i => ?_
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ π.F.natDegree
  · refine Or.inr ⟨(π.F.natDegree - (i + 1)) * π.wt, by rw [← add_mul]; congr 1; omega, ?_⟩
    have hc : ((i : MvPolynomial (Fin (n + 2)) ℤ) + 1).IsHomogeneous 0 := by
      simpa using isHomogeneous_C (Fin (n + 2)) ((i : ℤ) + 1)
    simpa using (π.homogeneous.2.1 (i + 1) hi).mul hc
  · left
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem num_some_is_weighted_homogeneous (k : ι) :
    (substitute_var_to_new_variable (π.num (some k))).IsWeightedHomogeneous (weighted_degree_sum_type _ π.wt) π.Δ.totalDegree := by
  simpa using substituted_polynomial_weighted_homogeneous (π.homogeneous.2.2 (some k))

end fourth_implication

open fourth_implication

def hilbert_irreducibility_data.span_set {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : hilbert_irreducibility_data s ρ w θ u v n) (m : ℕ) : Cone where
  θ := Fin (n + 2)
  η := Unit
  Φ := γ × α
  A := Unit
  wt := fun _ => π.wt
  I := Ideal.span {substitute_var_to_new_variable π.F}
  cohomology_at_zero := fun _ hG m => weighted_component_in_ideal (f_is_weighted_homogeneous π) hG m
  integral := fun y => ⟨π.F, π.monic.1, by cases y; exact Ideal.subset_span rfl⟩
  k₁ := 2 * m * π.Δ.totalDegree
  W := fun f : γ × α => (substitute_var_to_new_variable (π.num (some (v f.1))) * substitute_var_to_new_variable (π.num (some (θ f.2)))) ^ m
  is_weighted_homogeneous_2 := fun f => by
    have := ((num_some_is_weighted_homogeneous π (v f.1)).mul (num_some_is_weighted_homogeneous π (θ f.2))).pow m
    rw [show 2 * m * π.Δ.totalDegree = m • (π.Δ.totalDegree + π.Δ.totalDegree) by rw [smul_eq_mul]; ring]
    exact this
  bound := fun _ => {Sum.inr ()}
  eqn := fun _ _ => substitute_var_to_new_variable π.F
  in_ring := fun _ _ => Ideal.subset_span rfl
  Δ := fun _ => rename Sum.inl π.Δ * substitute_var_to_new_variable (Polynomial.derivative π.F)
  weighted_homogeneous := fun _ =>
    ⟨_, (rename_preserves_weighted_homogeneity_graded_kernel_cone_2 Sum.inl_injective (w' := weighted_degree_sum_type _ π.wt) (fun _ => rfl)
      π.homogeneous.1).mul (derivative_f_is_weighted_homogeneous π)⟩
  det_divides_delta := fun _ => by
    refine (dvd_of_eq ?_).trans (dvd_mul_left _ _)
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp) ⟨Sum.inr (), Finset.mem_singleton_self _⟩]
    exact derivative_of_substitution_weighted_homogeneous_substitution π.F
  span := fun _ _ hG => Ideal.mul_mem_left _ _ (Ideal.span_mono
    (by rintro _ rfl; exact ⟨⟨Sum.inr (), Finset.mem_singleton_self _⟩, rfl⟩) hG)

def bound_exponent_admissible_structure_main_existence (s m c : ℕ) : ℕ := c + 2 ^ ((m + 1) * (3 * s + 3) ^ 2)

def degree_bound_algebra : Prop := ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]
  (s ρ n m N : ℕ) (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (π : hilbert_irreducibility_data s ρ w θ u v n),
  bound_exponent_admissible_structure_main_existence s m (card γ * card α) ≤ N → (π.span_set m).bounded_size_condition N

def auxiliary_statement : Prop := ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]
  (s ρ b n m p₀ : ℕ) (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (π : hilbert_irreducibility_data s ρ w θ u v n),
  (∃ a, w (θ a) = 1) → 0 < m → π.subalgebra_extension_existence b p₀ →
    (π.span_set m).cone_witt_vector_condition 1 m (b * m + (π.F.natDegree - 1) * π.wt)
      fun _ => p₀ + b * m + π.F.natDegree * π.wt

def germ_transfer_statement : Prop := ∀ (G : ℕ → ℕ) (E : alg_indep_data_algebraic_independence_bounding) (s s' : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K)
  (T : E.τ → ι) (off : MvPolynomial ι ℤ) (F : Type) [Field F] (x : ι → F), good_function_structure_probabilistic_independence_bounds G → bounded_integral_presentation.approximation_condition_weighted_triple_approximation G →
  E.good_tuple_structure_truncated_gauge_approximation s w → w ∘ T = E.y → main_estimates_and_descent s' off → aeval w off ≠ 0 → val_in_adjoin w x → aeval x off = 0 →
    has_small_degree_annihilator (G^[3] (s + s')) (x ∘ T)

def height_inequality_statement_admissible_structure_main_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι α β γ : Type) [Fintype α] [Fintype β]
  [Fintype γ] (r ρ s₀ m : ℕ) (x : ι → F) (θ : α → ι) (u : β → ι) (v : γ → ι) (t : Fin r → F)
  (ℓ : Fin r → β × α × α → ℤ) (D : F) (ε C : ℝ), D ≠ 0 → (∃ a, x (θ a) ≠ 0) → x ∘ u ≠ 0 → x ∘ v ≠ 0 → 0 < m →
  0 ≤ ε → ε * (ρ + 1) ≤ 1 → 0 ≤ C → (∀ j q, (ℓ j q).natAbs ≤ s₀) →
  (∀ j, t j = ∑ q, (ℓ j q : F) * (x (u q.1) * x (θ q.2.1) ^ ρ * x (θ q.2.2))) →
  logHeight (fun f : γ × α => (D * x (v f.1) * (D * x (θ f.2))) ^ m) / finrank ℚ F ≤
      (m + ε) * logHeight t / finrank ℚ F + (Real.log |(discr F : ℝ)| / finrank ℚ F + C) →
    logHeight (x ∘ v) ≤ logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      (logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)|) / m +
        finrank ℚ F * (C + 2 * Real.log (card (β × α × α)) + 2 * Real.log (s₀ + 1))

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
