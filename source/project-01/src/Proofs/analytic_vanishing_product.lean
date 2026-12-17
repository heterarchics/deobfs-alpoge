import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.cayley_transform_symmetry
import Proofs.quadratic_form_bound

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem product_of_vanishing_analytic_functions {ι : Type} (S : Finset ι) {h : ι → Matrix (Fin g) (Fin g) ℂ → ℂ} (a : ∀ i ∈ S, big_o_power r 0 (h i)) :
    big_o_power r 0 fun Ω => ∏ i ∈ S, h i Ω := by
  rw [← Finset.prod_fn]
  exact Finset.prod_induction _ _ (fun _ _ => big_o_power.mul)
    (fun _ _ => ⟨fun _ => 1, diffContOnCl_const, fun _ _ => by simp⟩) a

theorem linear_combination_vanishing_preserved (z : r ≠ 0) {l : ℕ} (x : (Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) → ℂ) {M : End ℂ (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ)}
    (m : monomial_map_structure M) : big_o_power r 0 fun Ω => ∑ m, x m * ∏ j, M (fin_function_fin_equiv_combinatorics r Ω) (m j) := by
  obtain ⟨p, ε, -, -, e⟩ := m.mon
  convert from_vanishing_sums z (N := 0) (x := fun m => x (fun j => p.symm (m j)) * ∏ j, ε (p.symm (m j)))
    (fun _ k => absurd k (Nat.not_lt_zero _)) using 2 with W
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => p) _ _ fun m => by
    simp [e, Finset.prod_mul_distrib, mul_assoc]

theorem analytic_zero_product_implies_factor_zero {ι : Type} (S : Finset ι) {F : ι → monomial_product_eval_multilinear_expansion_and_weighted_bounds g → ℂ}
    (a : ∀ i, AnalyticOnNhd ℂ (F i) {u | symmetric_positive_definite_imaginary (sum_is_type_fn u)}) (h : ∀ u, symmetric_positive_definite_imaginary (sum_is_type_fn u) → ∏ i ∈ S, F i u = 0) :
    ∃ i ∈ S, ∀ u, symmetric_positive_definite_imaginary (sum_is_type_fn u) → F i u = 0 := by
  obtain ⟨o, c, u, m⟩ := positive_def_set_open_connected_nonempty (g := g)
  by_contra! n
  have : ∀ i ∈ S, ∃ V, IsOpen V ∧ {u | symmetric_positive_definite_imaginary (sum_is_type_fn u)} ⊆ closure V ∧ ∀ u ∈ V, F i u ≠ 0 := fun i k => by
    refine ⟨_, (a i).continuousOn.isOpen_inter_preimage o (isOpen_compl_singleton (x := 0)),
      fun w p => by_contra fun q => ?_, fun _ p => p.2⟩
    obtain ⟨v, v₁, v₂⟩ := n i k
    refine v₂ ((a i).eqOn_zero_of_preconnected_of_eventuallyEq_zero c p ?_ v₁)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds q, o.mem_nhds p] with y y₁ y₂
    exact by_contra fun y₃ => y₁ (subset_closure ⟨y₂, y₃⟩)
  suffices ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ {u | symmetric_positive_definite_imaginary (sum_is_type_fn u)} ∧ ∀ u ∈ V, ∏ i ∈ S, F i u ≠ 0 by
    obtain ⟨V, -, ⟨w, p⟩, q, q'⟩ := this
    exact q' w p (h w (q p))
  clear n h
  induction S using Finset.cons_induction with
  | empty => exact ⟨_, o, ⟨u, m⟩, le_rfl, by simp⟩
  | cons i S k ih =>
    obtain ⟨V, v₁, ⟨w, p⟩, v₂, v₃⟩ := ih fun j q => this j (Finset.mem_cons_of_mem q)
    obtain ⟨V', w₁, w₂, w₃⟩ := this i (Finset.mem_cons_self _ _)
    exact ⟨V ∩ V', v₁.inter w₁, mem_closure_iff.1 (w₂ (v₂ p)) V v₁ p, fun _ q => v₂ q.1, fun y q => by
      rw [Finset.prod_cons]
      exact mul_ne_zero (w₃ y q.2) (v₃ y q.1)⟩

open divisibility_constraints_full.H in
theorem computable_vanishing_bound_for_matrix_sums : ∃ A : ℕ → ℕ, Computable A ∧ Monotone A ∧ ∀ (g r l : ℕ), 2 ∣ r → r ≠ 0 →
    ∀ x : (Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) → ℂ, (∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat < A (g + r) * (l + 1) →
      ∑ m, x m * row m (ex (1 / r ^ 2)) M = 0) → ∀ Ω, symmetric_positive_definite_imaginary Ω → ∑ m, x m * ∏ j, fin_function_fin_equiv_combinatorics r Ω (m j) = 0 := by
  obtain ⟨A, a₁, a₂, h⟩ := vanishing_lifting
  have e : computable_and_monotone fun n => (n + 1) ^ n * (n + 1) ^ n := (identity_is_computable_monotone.pow identity_is_computable_monotone).mul (identity_is_computable_monotone.pow identity_is_computable_monotone)
  have c := computable_and_monotone.mul ⟨a₁, a₂⟩ ((e.mul ((constant_is_computable_monotone 2).mul (identity_is_computable_monotone.pow (constant_is_computable_monotone 2)))).pow e)
  refine ⟨_, c.1, c.2, fun g r l d z x hx Ω s => ?_⟩
  classical
  obtain ⟨f, c⟩ := unitary_finite_bound (g := g) z
  rw [Set.ncard_eq_toFinset_card _ f] at c
  let F : (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ) → ℂ := fun y => ∑ m, x m * ∏ j, y (m j)
  have v := h g r (l * f.toFinset.card) d z (fun y => ∏ M ∈ f.toFinset, F (M y))
    (continuous_finsetProd _ fun M _ => (by fun_prop : Continuous F).comp M.continuous_of_finiteDimensional)
    (fun c y => by
      simp only [F, map_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (c ^ l),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, pow_mul])
    fun M m => by
      obtain ⟨M', m', i⟩ := m.inv_2 z
      have := (from_vanishing_sums z (N := A (g + r) * (l * f.toFinset.card + 1)) fun M k => hx M (k.trans_le ?_)).mul
        (product_of_vanishing_analytic_functions (f.toFinset.erase M') fun L o =>
          linear_combination_vanishing_preserved z x ((f.mem_toFinset.1 (Finset.mem_of_mem_erase o)).mul m))
      · convert this using 1
        funext W
        rw [← Finset.mul_prod_erase _ _ (f.mem_toFinset.2 m'), ← End.mul_apply, i]
        rfl
      rw [mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      rw [mul_add, mul_one, mul_comm]
      have : r ^ g ≤ (g + r + 1) ^ (g + r) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      refine add_le_add (Nat.mul_le_mul_right _ (c.trans ((Nat.pow_le_pow_left (Nat.le_succ_of_le ?_) _).trans
        (Nat.pow_le_pow_right (by omega) (by gcongr))))) (Nat.one_le_pow _ _ (by omega))
      gcongr
      omega
  obtain ⟨M, m, k⟩ := analytic_zero_product_implies_factor_zero f.toFinset (F := fun M u => F (M (count_ones r u))) (fun M u o =>
    (Finset.analyticAt_fun_sum _ fun m _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ =>
      (((LinearMap.proj (m j) ∘ₗ M).toContinuousLinearMap).analyticAt _).comp (cayley_map_analytic_on_positive_def u o))))
    fun u o => by
      simp only [count_ones, F, map_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        mul_left_comm _ (_ ^ l), Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (v _ o)
  obtain ⟨M', m', i⟩ := (f.mem_toFinset.1 m).inv_2 z
  obtain ⟨u, o, e⟩ := cayley_image_equals_target_set.ge (m'.map _ ⟨Ω, 1, s, one_ne_zero, (one_smul _ _).symm⟩)
  have := k u o
  rwa [e, ← End.mul_apply, mul_eq_one_comm.1 i] at this

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
