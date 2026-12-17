import Proofs.graded_ideal_witt_constructions
import Proofs.core_property_existence

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_closure

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def main_vanishing_condition (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) :
    Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, bounded_height_framework.negation_vector (z l) ≤ τ l * J ∧ τ l ≤
        k) →
    (∀ i, bounded_height_framework.height_bound_algebraic_independence k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, bounded_height_framework.height_bound_algebraic_independence k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        bounded_height_framework.negation_vector (eval z (u j f)) ≤ k * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (bounded_height_framework.negation_vector (eval z (u j f)) / J)) →
    M ≠ 0 → bounded_height_framework.negation_vector M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ bounded_height_framework.null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k
          (fun i => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i)) τ γ
          (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) F = 0

theorem null_bound_monotone_in_k (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') {c : ℝ} (hc : 0 < c) (r : witt_vector_family p κ (computable_with_exp_bound K fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n) (j : ℕ) :
    bounded_height_framework.null p K n k r τ γ U j ≤
      bounded_height_framework.null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k' :=
    fun h => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ,
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K τ x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine mem_closed_sublevel_iff.2 fun a ha => ?_
    have e : field_extension_degree p (fun l => τ l / c) a = field_extension_degree p τ a / c := by
      simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (mem_closed_sublevel_iff.1 h a ha) hc.le
  have base : bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r ≤ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k' r := Submodule.map_mono
      (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left base _) ih) one))

theorem implies_number_field_height_closure {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k J₀ Q : ℕ} (hk : 0 < k) (h : bounded_height_framework.witt_vector_submodule_bounds ι κ φ n s (4 * k ^ 2) J₀ Q) :
    main_vanishing_condition ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M left_kernel_of_one_minus_eps hz hρ hu hM h_main_2
  have hc : (0 : ℝ) < 4 * k := by positivity
  have eisenstein_lambert_series : 0 ≤ J := (Nat.cast_nonneg J₀).trans left_kernel_of_one_minus_eps
  have degree_le_x : k ≤ 4 * k ^ 2 := by nlinarith
  have h_period_domain_exists : J ≤ 4 * k * J := by nlinarith [(Nat.one_le_cast (α := ℝ)).2 hk]
  have from_good {F : MvPolynomial ι ℤ} (hF : bounded_height_framework.height_bound_algebraic_independence k Q J F) : bounded_height_framework.height_bound_algebraic_independence (4 * k ^ 2)
      Q (4 * k * J) F :=
    ⟨hF.1.trans degree_le_x, fun a => (hF.2 a).trans h_period_domain_exists⟩
  obtain ⟨p, hp, h_mem_filter_snd, hkp, hF⟩ :=
    h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M (left_kernel_of_one_minus_eps.trans h_period_domain_exists)
      (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
      (fun i => ⟨from_good (hρ i).1, (hρ i).2⟩)
      (fun j hj => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
        refine ⟨fun f => ⟨from_good (h₁ f).1, (h₁ f).2.1.trans degree_le_x, (h₁ f).2.2.1,
          by linarith [(h₁ f).2.2.2]⟩, h₂, div_nonneg h₃ hc.le, ?_⟩
        have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
          push_cast
          field_simp
        have e₂ : ∑ f, (g j f : ℝ) * (bounded_height_framework.negation_vector (eval z (u j f)) / (4 * k * J)) =
            (∑ f, (g j f : ℝ) * (bounded_height_framework.negation_vector (eval z (u j f)) / J)) / (4 * k) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun f _ => by
            rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right h₄ hc.le)
      hM (h_main_2.trans (mul_le_mul (Nat.cast_le.2 degree_le_x) h_period_domain_exists eisenstein_lambert_series (Nat.cast_nonneg _)))
  exact ⟨p, hp, h_mem_filter_snd, degree_le_x.trans_lt hkp,
    fun F hF' => hF F (null_bound_monotone_in_k p _ n degree_le_x hc _ τ γ _ s hF')⟩

end multivariate_polynomial_homogeneous.number_field_height_closure
