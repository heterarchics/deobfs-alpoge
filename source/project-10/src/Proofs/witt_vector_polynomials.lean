module
public import Proofs.diophantine_approximation_2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.shift_invariance_bounds

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {ι : Type}

theorem witt_polynomial_monotone_in_gamma {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem witt_polynomial_submultiplicative (γ γ' : ℝ) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hx hy

theorem witt_norm_antitone_in_threshold {κ : Type} {t t' : ℝ} (h : t ≤ t') (k : ℕ) (r : tree_truncation_data p κ (witt_mv_polynomial K n ι)) :
    perturbed_point p K n t' k r ≤ perturbed_point p K n t k r :=
  Submodule.map_mono (inf_le_inf_right _ fun _ hQ => mem_closed_superlevel_iff.2 fun a ha => h.trans (mem_closed_superlevel_iff.1 hQ a ha))

theorem witt_vector_pow_coeff_zero_witt_filtration_predicates {S : Type} [CommRing S] (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, WittVector.one_coeff_zero]
  | succ e ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem witt_eval_rename_commutes {σ τ S : Type} [CommRing S] [Algebra K S] (f : σ → τ) (x : τ → WittVector p S)
    (P : MvPolynomial σ (WittVector p K)) : witt_eval_hom_witt_vector_polynomial_idioms p K x (rename f P) = witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ f) P := by
  simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_rename]

theorem witt_eval_variable {σ S : Type} [CommRing S] [Algebra K S] (x : σ → WittVector p S) (l : σ) :
    witt_eval_hom_witt_vector_polynomial_idioms p K x (X l) = x l := by
  simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_X]
end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β : Type}

def witt_fraction_linear_form (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (l : β) :
    MvPolynomial (α ⊕ β) (WittVector p K) :=
  rename Sum.inl den * X (Sum.inr l) - rename Sum.inl (num l)

theorem rel_as_witt_evaluation (n : ℕ) (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) :
    rel p K n den num = fun l => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p _ K) (witt_fraction_linear_form den num l) := by
  funext l
  simp only [witt_fraction_linear_form, map_sub, map_mul, witt_eval_rename_commutes, witt_eval_variable]
  rfl

theorem witt_linear_form_degree_bound {c : ℕ} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) :
    (witt_fraction_linear_form den num l).totalDegree ≤ c + 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans hden) 1
  · exact (totalDegree_rename_le _ _).trans ((hnum l).trans (Nat.le_succ c))
end

theorem relation_descend : bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.frobenius_ghost_witt_identities := by
  intro hT p _ K _ _ n α β _ _ den num c e θ b A C Y I hn hden hnum hC hH hI
  classical
  obtain ⟨-, h_indep_family, h_alg_indep_basis, -, -⟩ := hT p K n
  set M := Submodule.span K {x | ∃ I', dual_vector_sum_formula p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔
    evaluation_submodule_bounded_height_framework p K n b (rel p K n den num)
  have h_ideal_membership_2 : perturbed_point p K n 1 b (rel p K n den num) = evaluation_submodule_bounded_height_framework p K n b (rel p K n den num) := rfl
  have key : ∀ J : grid_index_type fun _ : α ⊕ β => n, dual_vector_sum_formula p 1 J ≤ θ →
      D p K J (witt_denominator_power p K n den ^ e * A) ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((c + 2) * b : ℕ) := by
    intro J left_kernel_of_one_minus_eps
    have h1 : D p K J (witt_denominator_power p K n den ^ e * A - C * Y) ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((c + 2) * b : ℕ) := by
      rw [rel_as_witt_evaluation] at hH
      have := h_indep_family (witt_fraction_linear_form den num) (c + 1) b ((θ + 1 : ℕ) : ℝ) (b : ℝ) J _
        (witt_linear_form_degree_bound hden hnum) hH
      rw [← rel_as_witt_evaluation] at this
      refine mul_le_mul' ?_ (witt_polynomial_monotone_in_gamma ?_) this
      · refine (witt_norm_antitone_in_threshold ?_ b _).trans (h_ideal_membership_2.le.trans le_sup_right)
        push_cast
        linarith
      · push_cast
        linarith
    have h2 : D p K J (C * Y) ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((c + 2) * b : ℕ) := by
      rw [hasse_derivative_mul]
      refine Submodule.sum_mem _ fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have total_coeff_degree := weighted_sum_additive_in_finsupp (p := p) (1 : α ⊕ β → ℝ) q.1 q.2
      rw [hq] at total_coeff_degree
      have h0 := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.1
      have k_nonneg := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.2
      rw [mul_comm (D p K q.1 C)]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span
        (show D p K q.2 Y ∈ {x | ∃ I', dual_vector_sum_formula p 1 I' ≤ θ ∧ x = D p K I' Y} from ⟨q.2, ?_, rfl⟩)))
        (witt_polynomial_monotone_in_gamma ?_ (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 q.1 hC))
      · linarith
      · have : (0 : ℝ) ≤ (c : ℝ) * b := by positivity
        push_cast
        nlinarith
    have := add_mem h1 h2
    rwa [map_sub, sub_add_cancel] at this
  have find_spec_prop : (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K)).totalDegree ≤ c * e :=
    (totalDegree_rename_le _ _).trans ((totalDegree_pow _ _).trans (by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right e hden))
  have h_witt_eval_idiom : (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : α ⊕ β => n) K)
      (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K))).coeff 0 ^ p ^ (n - 1) =
      witt_denominator_power p K n (β := β) den ^ e := by
    rw [witt_eval_rename_commutes, map_pow, witt_vector_pow_coeff_zero_witt_filtration_predicates, witt_denominator_power, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rfl
  have hB := (h_alg_indep_basis (rename Sum.inl (den ^ e)) (c * e) (θ + 1) A I hn find_spec_prop (by push_cast; linarith)).1
  rw [h_witt_eval_idiom, ← pow_mul] at hB
  have h_deformation : Submodule.span K {x | ∃ I', dual_vector_sum_formula p 1 I' ≤ dual_vector_sum_formula p 1 I ∧ x = D p K I' (witt_denominator_power p K n den ^ e * A)} ≤
      M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((c + 2) * b : ℕ) :=
    Submodule.span_le.2 fun _ ⟨I', hI', hx⟩ => hx ▸ key I' (hI'.trans hI)
  refine ((mul_le_mul' h_deformation le_rfl).trans ?_) hB
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((witt_polynomial_submultiplicative _ _).trans (witt_polynomial_monotone_in_gamma (le_of_eq ?_)))
  push_cast
  ring

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
