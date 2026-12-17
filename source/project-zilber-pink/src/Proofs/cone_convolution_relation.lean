import Proofs.vandermonde_row_invariance

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace row_operation_invariance

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem shift_rearrangement {E E' : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.def_dense_subspace_set n E) x) (hx' : Cone (S.def_dense_subspace_set n E) x') (hy : Cone (S.def_dense_subspace_set n E') y)
    (hy' : Cone (S.def_dense_subspace_set n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have sub := (S.cone_nonempty_and_members_in_E h₁).2
  have sub' := (S.cone_nonempty_and_members_in_E h₂).2
  exact (pythagorean_indep_families ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem shift_subadditive_bounds (hγ : polynomial_function_family p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : cone_pairing_decomposition.approx_condition_A κ (S.row_update_single γ n a) (S.row_update_single γ n b)) (s' : cone_pairing_decomposition.approx_condition_A κ (S.row_update_single γ n a') (S.row_update_single γ n b')) :
    cone_pairing_decomposition.approx_condition_A κ (S.row_update_single γ n (a + a')) (S.row_update_single γ n (b + b')) := fun E E' hE => by
  have h_k_exists_3 := cone_pairing_decomposition.independence_add_scalar_multiple hE κ
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have h₃ := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_k_exists_3).1
  have m := fun {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) => S.cone_of_convolution hγ hE
  rw [S.convolution_additive_weighted_sum_generators hγ h₃, S.convolution_additive_weighted_sum_generators hγ h₁, S.convolution_additive_weighted_sum_generators hγ h₂, shift_rearrangement S h_k_exists_3 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    shift_rearrangement S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem shifted_relation_bound (hγ : polynomial_function_family p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, tag_of a (k + i) ≤ tag_of b k) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ i * χ) (S.row_update_single γ n a) (S.row_update_single γ n b) := by
  have single : ∀ (j : Fin n) t E, proper_analytic_action_data E →
      S.row_update_single γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.convolution_single_coordinate hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine cone_pairing_decomposition.induction_from_tail_bound (ι := Unit) i
    (P := fun A B => cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ i * χ) (S.row_update_single γ n fun k => A ((), k))
      (S.row_update_single γ n fun k => B ((), k)))
    (fun A B A' B' s s' => shift_subadditive_bounds S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.convolution_zero_vector γ _).trans (S.convolution_zero_vector γ _).symm)
  · have gen := (S.gauss_lemma_divisibility_general hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.G_at_zero_vanishes hγ hE]
    exact (S.convolution_zero_vector γ E).trans (normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3 t).symm
  · exact ((S.gauss_lemma_divisibility_general hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem decompose_two (hγ : polynomial_function_family p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → saturation_set → ZMod (p ^ n)}
    (hE : proper_analytic_action_data fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.multiset_product_of_family γ n E a = (S.row_update_single γ n (fun j => a (α, j)) (E α) ⊞₂ S.row_update_single γ n (fun j => a (β, j)) (E β)) ⊞₂
      span_of_finset_pairwise ((Finset.univ.erase α).erase β) fun δ => S.row_update_single γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.existence_orthogonal_cone_family hE
  flat.fin2_sum_eq_binary_op (u := fun δ => S.row_update_single γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.cone_of_convolution hγ ((indep_pi_iff.1 hE).1 δ) _)

end row_operation_invariance

theorem main_theorem_instance_witt_vector_fundamentals_2 : row_operation_invariance := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := integrable_indicator_set (p := p) hU.measurableSet hI
  have product_update_split : proper_analytic_action_data fun ω δ => Function.update E α (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using cone_pairing_decomposition.linear_update_preserves_property hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [row_operation_invariance.decompose_two S hγ product_update_split e, row_operation_invariance.decompose_two S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, row_operation_invariance.shifted_relation_bound S hγ i χ hl _ _ (cone_pairing_decomposition.equidistributed_pair_iff hE e)]
  refine congrArg _ (finite_sum_congruence_scaled_grid_lattice_3 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
