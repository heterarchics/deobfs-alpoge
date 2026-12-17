import Proofs.transfer_conductor_valuation
import Proofs.squarefree_pull_divisibility

namespace E291425
open MvPolynomial NumberField Height Filter
variable {N : ℕ}

structure auxiliary_data_bundle (f : homogeneous_injective_system dual_algebraic_closure_Q N) where
  two_le : 2 ≤ f.d
  x : ℕ → Fin (N + 1) → dual_algebraic_closure_Q
  step : ∀ n, x (n + 1) = f.primrec_fst_of_tuple (x n)
  h_indep : ∀ m n, m ≠ n → ∀ c : dual_algebraic_closure_Q, x m ≠ c • x n

namespace auxiliary_data_bundle
variable {f : homogeneous_injective_system dual_algebraic_closure_Q N} (o : auxiliary_data_bundle f)

theorem iterate_step_composition (m n : ℕ) : o.x (m + n) = (f.pow n).primrec_fst_of_tuple (o.x m) := by
  rw [homogeneous_injective_system.pow_eval_iterate]
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, o.step, ih, Function.iterate_succ_apply']

theorem descent_to_intermediate_field : ∃ K : Subfield dual_algebraic_closure_Q, NumberField K ∧ (∀ n i, o.x n i ∈ K) ∧ ∀ i α, (f.F i).coeff α ∈ K := by
  classical
  obtain ⟨K, h1, h2⟩ := subgroup_eigenvalue_algebraicity (Finset.univ.image (o.x 0) ∪ Finset.univ.biUnion fun i => (f.F i).coeffs)
  have h3 : ∀ i α, (f.F i).coeff α ∈ K := fun i α => by
    by_cases h : (f.F i).coeff α = 0
    · exact h ▸ K.zero_mem
    · exact h2 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, coeff_mem_coeffs α h⟩))
  refine ⟨K, h1, fun n => ?_, h3⟩
  induction n with
  | zero => exact fun i => h2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  | succ n ih => exact fun i => o.step n ▸ eval_mem (fun α _ => h3 i α) ih

theorem function_growth_bounds (K : Subfield dual_algebraic_closure_Q) [NumberField K] (hx : ∀ n i, o.x n i ∈ K) (hF : ∀ i α, (f.F i).coeff α ∈ K) :
    ∃ a b : ℝ, 0 < a ∧ (∀ n, logHeight (fun i => alg_indep_elim K (o.x n i)) ≤ b * f.d ^ n) ∧
      ∀ᶠ n in atTop, a * f.d ^ n ≤ logHeight fun i => alg_indep_elim K (o.x n i) := by
  choose F e1 e2 using fun i => gen_sub_iterate K (f.F i) (hF i)
  obtain ⟨C, hC⟩ := homogeneous_map_logHeight_bounded_error (k := dual_algebraic_closure_Q) F f.d (fun i => e2 i _ (f.hom i)) fun y h => f.factorial_from_nonvanishing y fun i => by
    rw [← e1, eval_map]; exact h i
  have h1 : ∀ n, K.subtype ∘ (fun i => alg_indep_elim K (o.x n i)) = o.x n := fun n => funext fun i => subfield_elem_or_zero_coe (hx n i)
  refine logHeight_growth_rate (fun n i => alg_indep_elim K (o.x n i)) f.d o.two_le C (fun n => ?_) fun m n h c e =>
    o.h_indep m n h c (by rw [← h1 m, ← h1 n, e]; rfl)
  rw [show (fun i => alg_indep_elim K (o.x (n + 1) i)) = fun i => eval (fun j => alg_indep_elim K (o.x n j)) (F i) from funext fun i =>
    K.subtype.injective (by rw [map_eval, h1, e1]; exact (subfield_elem_or_zero_coe (hx _ i)).trans (congrFun (o.step n) i))]
  exact hC _

theorem orbit_eventually_not_proportional (p : Fin (N + 1) → dual_algebraic_closure_Q) : ∀ᶠ n in atTop, ∀ c : dual_algebraic_closure_Q, o.x n ≠ c • p := by
  by_cases h : ∃ (m : ℕ) (c : dual_algebraic_closure_Q), o.x m = c • p
  · obtain ⟨m, c, h⟩ := h
    have hc : c ≠ 0 := fun e => o.h_indep m (m + 1) (by omega) 0 (by rw [h, e, zero_smul, zero_smul])
    filter_upwards [eventually_gt_atTop m] with n hn c' e
    exact o.h_indep n m hn.ne' (c' / c) (by rw [e, h, smul_smul, div_mul_cancel₀ _ hc])
  · exact Eventually.of_forall fun n c e => h ⟨n, c, e⟩

end auxiliary_data_bundle
end E291425
