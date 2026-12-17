module
public import Proofs.field_pair_relation
public import Proofs.galois_covering_bound
public import Proofs.weighted_entropy_sections

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sum_elim_fiber_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

def sum_elim_family_sum_elim_fiber_independence {κ : Type} {Γ Θ : κ → Type} (E : ∀ α, saturation_set → Γ α) (V : ∀ α, saturation_set → Θ α) :
    ∀ j : κ ⊕ κ, saturation_set → Sum.elim Γ Θ j
  | .inl α => E α
  | .inr α => V α

theorem sum_elim_preserves_independence {Γ₁ : Type} {W₁ : saturation_set → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, saturation_set → Θ α} (hV : proper_analytic_action_data fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Γ : κ → Type} {E : ∀ α, saturation_set → Γ α} (hE : ∀ α, measurable_wrt (E α) W₁)
    (h_eisenstein_data : mutually_independent E) : mutually_independent (sum_elim_family_sum_elim_fiber_independence E V) := by
  obtain ⟨deriv_u_eq_one, -⟩ := indep_pi_iff.mp hV
  have h_norm_bound_31 : Indep (fun o α => V α o) (fun o α => E α o) :=
    hVW.mono (fun _ _ h => h) (fun ω ω' h => funext fun α => hE α ω ω' h)
  refine ⟨fun j => ?_, fun c => ?_⟩
  · cases j with
    | inl α => exact h_eisenstein_data.1 α
    | inr α => exact (deriv_u_eq_one α).1
  · have homogeneous_form_eval_diophantine_approximation_main_2 : (fun ω => ∀ j, sum_elim_family_sum_elim_fiber_independence E V j ω = c j) = fun ω =>
        (fun α => V α ω) = (fun α => c (.inr α)) ∧ (fun α => E α ω) = (fun α => c (.inl α)) := by
      funext ω
      apply propext
      constructor
      · intro h
        exact ⟨funext fun α => h (.inr α), funext fun α => h (.inl α)⟩
      · rintro ⟨h1, h2⟩ j
        cases j with
        | inl α => exact congrFun h2 α
        | inr α => exact congrFun h1 α
    have h_trunc_error_bound : probability_x (fun ω => (fun α => E α ω) = (fun α => c (.inl α))) =
        ∏ α, probability_x (fun ω => E α ω = c (.inl α)) := by
      rw [← h_eisenstein_data.2 (fun α => c (.inl α))]
      congr 1
      funext ω
      exact propext funext_iff
    have h_pullback_eq : probability_x (fun ω => (fun α => V α ω) = (fun α => c (.inr α))) =
        ∏ α, probability_x (fun ω => V α ω = c (.inr α)) := by
      have house_one_le_one_house_function_and_theta_polynomials : ∀ α, probability_x (fun ω => V α ω = c (.inr α)) = 1 / Fintype.card (Θ α) :=
        fun α => (deriv_u_eq_one α).2 (c (.inr α))
      rw [hV.2 (fun α => c (.inr α)), Finset.prod_congr rfl fun α _ => house_one_le_one_house_function_and_theta_polynomials α, Fintype.card_pi]
      simp only [one_div, Nat.cast_prod, Finset.prod_inv_distrib]
    show probability_x (fun ω => ∀ j, sum_elim_family_sum_elim_fiber_independence E V j ω = c j) = ∏ j, probability_x (fun ω => sum_elim_family_sum_elim_fiber_independence E V j ω = c j)
    rw [homogeneous_form_eval_diophantine_approximation_main_2, h_norm_bound_31.2.2 (fun α => c (.inr α)) (fun α => c (.inl α)), Fintype.prod_sum_type, h_pullback_eq, h_trunc_error_bound, mul_comm]
    rfl

end additive_combinatorics_sieve.Field.field_galois_approximation.sum_elim_fiber_independence
