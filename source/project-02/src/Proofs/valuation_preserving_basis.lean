import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3
import Proofs.norm_cons_perturbation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.monotone_sequence_condition

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν ν' : V → ℝ≥0}

theorem valuation_preserving_inductive_step {n : ℕ}
    (ih : ∀ e f : Fin n → V, orthogonal_basis b ν e → orthogonal_basis b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        orthogonal_basis b ν E ∧ orthogonal_basis b ν' fun i => C i • E i)
    (e f : Fin (n + 1) → V) (g : Fin (n + 1) → Fin (n + 1) → Ω) (he : orthogonal_basis b ν e) (hf : orthogonal_basis b ν' f)
    (hfg : ∀ i, f i = ∑ j, g i j • e j) (hmax : ∀ i j, b (g i j) ≤ b (g 0 0)) (h0 : g 0 0 ≠ 0) :
    ∃ (E : Fin (n + 1) → V) (C : Fin (n + 1) → Ω),
      Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        orthogonal_basis b ν E ∧ orthogonal_basis b ν' fun i => C i • E i := by
  have corollary_Q : 0 < b (g 0 0) := (Valuation.pos_iff b).mpr h0
  have hq : ∀ i j, b (g i j / g 0 0) ≤ 1 := fun i j => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hmax i j) corollary_Q.le
  have coroot_commutes_with_other_e : orthogonal_basis b ν (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) = e := Fin.cons_self_tail e
    rwa [h1]
  have hf' : orthogonal_basis b ν' (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) = f := Fin.cons_self_tail f
    rwa [h1]
  set u := e 0 + ∑ j : Fin n, (g 0 j.succ / g 0 0) • e j.succ with h_u_exists_2
  have analytic_approx := orthogonal_basis.norm_cons_head_perturbation coroot_commutes_with_other_e (t := fun j : Fin n => g 0 j.succ / g 0 0) fun j => hq 0 j.succ
  have iterated_tower_bounds_2 := orthogonal_basis.norm_cons_tail_perturbation hf' (t := fun i : Fin n => -(g i.succ 0 / g 0 0)) fun i => by
    rw [Valuation.map_neg]; exact hq i.succ 0
  set fs : Fin n → V := fun i => f i.succ + -(g i.succ 0 / g 0 0) • f 0 with h_fs_def
  set e_image_finset : Fin n → V := fun j => e j.succ with h_e_image_def
  have hu : g 0 0 • u = f 0 := by
    rw [hfg 0, Fin.sum_univ_succ, h_u_exists_2, smul_add, Finset.smul_sum]
    simp only [smul_smul, mul_div_cancel₀ _ h0]
  have hmem : ∀ i, fs i ∈ Submodule.span Ω (Set.range e_image_finset) := by
    intro i
    have hc : g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0) = 0 := by
      rw [smul_smul, ← add_smul, neg_mul, div_mul_cancel₀ _ h0, add_neg_cancel, zero_smul]
    have hsum : ∀ c : Fin n → Ω, ∑ j : Fin n, c j • e j.succ ∈ Submodule.span Ω (Set.range e_image_finset) := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hx : fs i = (g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0)) +
        (∑ j : Fin n, g i.succ j.succ • e j.succ + -(g i.succ 0 / g 0 0) • ∑ j : Fin n, g 0 j.succ • e j.succ) := by
      rw [h_fs_def]
      simp only
      rw [hfg, hfg, Fin.sum_univ_succ, Fin.sum_univ_succ, smul_add]
      abel
    rw [hx, hc, zero_add]
    exact Submodule.add_mem _ (hsum _) (Submodule.smul_mem _ _ (hsum _))
  have transcendence_linear_dependence_from_unique_derivation : orthogonal_basis b ν e_image_finset := orthogonal_basis.tail_sum_nnreal coroot_commutes_with_other_e
  have bilinear_form_sub_left : orthogonal_basis b ν' fs := orthogonal_basis.tail_sum_nnreal iterated_tower_bounds_2
  have h_deformation : Submodule.span Ω (Set.range fs) = Submodule.span Ω (Set.range e_image_finset) :=
    lin_indep_equal_span bilinear_form_sub_left.linear_independent_preserved transcendence_linear_dependence_from_unique_derivation.linear_independent_preserved hmem
  obtain ⟨E', C', h_eval_nonzero_3, transcendence_prop, h_transcendence_conclusion⟩ := ih e_image_finset fs transcendence_linear_dependence_from_unique_derivation bilinear_form_sub_left h_deformation
  have h_orth_basis_2 : orthogonal_basis b ν (Fin.cons u E' : Fin (n + 1) → V) := orthogonal_basis.span_preserving_cons_extension analytic_approx transcendence_prop h_eval_nonzero_3
  have hCE : (fun i => (Fin.cons (g 0 0) C' : Fin (n + 1) → Ω) i • (Fin.cons u E' : Fin (n + 1) → V) i) =
      Fin.cons (f 0) fun i => C' i • E' i := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hu
    · simp
  refine ⟨Fin.cons u E', Fin.cons (g 0 0) C', ?_, h_orth_basis_2, ?_⟩
  · refine lin_indep_equal_span h_orth_basis_2.linear_independent_preserved he.linear_independent_preserved fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩))
    · simp only [Fin.cons_succ]
      have h1 : E' i ∈ Submodule.span Ω (Set.range e_image_finset) := h_eval_nonzero_3 ▸ Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.span_mono (Set.range_comp_subset_range Fin.succ e) h1
  · rw [hCE]
    refine orthogonal_basis.span_preserving_cons_extension (x := fs) iterated_tower_bounds_2 h_transcendence_conclusion ?_
    refine lin_indep_equal_span h_transcendence_conclusion.linear_independent_preserved bilinear_form_sub_left.linear_independent_preserved fun i => ?_
    rw [h_deformation, ← h_eval_nonzero_3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem loc_finite_support (n : ℕ) :
    ∀ e f : Fin n → V, orthogonal_basis b ν e → orthogonal_basis b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        orthogonal_basis b ν E ∧ orthogonal_basis b ν' fun i => C i • E i := by
  induction n with
  | zero =>
    intro e f he hf _
    refine ⟨e, fun _ => 0, rfl, he, ?_⟩
    have h1 : (fun i : Fin 0 => (0 : Ω) • e i) = f := funext fun i => i.elim0
    rw [h1]
    exact hf
  | succ n ih =>
    intro e f he hf hs
    have hmem : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg using fun i => orthogonal_basis.basis_image_in_span (f i) (hmem i)
    obtain ⟨⟨k, l⟩, -, exists_compatible_beta⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin (n + 1) × Fin (n + 1) => b (g p.1 p.2)) Finset.univ_nonempty
    have h0 : g k l ≠ 0 := by
      intro h
      have hz : ∀ j, g 0 j = 0 := fun j => (Valuation.zero_iff b).mp
        (le_antisymm ((exists_compatible_beta (0, j) (Finset.mem_univ _)).trans (by rw [h, Valuation.map_zero])) (by positivity))
      have h1 := hf.apply 0
      rw [hg 0] at h1
      simp only [hz, zero_smul, Finset.sum_const_zero] at h1
      rw [hf.witt_map_zero] at h1
      exact zero_ne_one h1
    let σ := Equiv.swap (0 : Fin (n + 1)) k
    let τ := Equiv.swap (0 : Fin (n + 1)) l
    have hrange : Set.range (e ∘ τ) = Set.range e := τ.surjective.range_comp e
    obtain ⟨E, C, hE, h_orth_basis_2, operator_sum_decomp⟩ := valuation_preserving_inductive_step ih (e ∘ τ) (f ∘ σ) (fun i j => g (σ i) (τ j))
      (orthogonal_basis.norm_attains_sup_equiv he τ) (orthogonal_basis.norm_attains_sup_equiv hf σ)
      (fun i => by
        simp only [Function.comp_apply]
        rw [hg (σ i)]
        exact (Equiv.sum_comp τ fun j => g (σ i) j • e j).symm)
      (fun i j => by
        simp only [σ, τ, Equiv.swap_apply_left]
        exact exists_compatible_beta (σ i, τ j) (Finset.mem_univ _))
      (by simpa [σ, τ] using h0)
    exact ⟨E, C, hE.trans (by rw [hrange]), h_orth_basis_2, operator_sum_decomp⟩

theorem drop_valuation_formula {r : ℕ} {W : Submodule Ω V} {E : Fin r → V} {C : Fin r → Ω} (h_reduced_basis_det : reduced_basis_det_valuation)
    (hE : Submodule.span Ω (Set.range E) = W) (h_orth_basis_2 : orthogonal_basis b ν E) (operator_sum_decomp : orthogonal_basis b ν' fun i => C i • E i) :
    drop ν ν' W = ∑ i, neg_log (b (C i)) := by
  have : FiniteDimensional Ω W := has_orthogonal_basis.power_basis_setup_finite_dim ⟨r, E, hE, h_orth_basis_2⟩
  have valuation_compat_4 : ∀ i, C i ≠ 0 := by
    intro i hi
    have h1 := operator_sum_decomp.apply i
    simp only [hi, zero_smul] at h1
    rw [operator_sum_decomp.witt_map_zero] at h1
    exact zero_ne_one h1
  let τ := finCongr (has_orthogonal_basis.finrank_eq_span_dim h_orth_basis_2 hE)
  have h_k_exists : Submodule.span Ω (Set.range (E ∘ τ)) = W := by
    rw [τ.surjective.range_comp E, hE]
  have hm : ∀ i, lift_to_extended_index W i ∈ Submodule.span Ω (Set.range (E ∘ τ)) := fun i => by
    rw [h_k_exists]; exact basis_element_in_submodule W i
  choose G' hG using fun i => orthogonal_basis.basis_image_in_span (lift_to_extended_index W i) (hm i)
  let G : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := G'
  have hv1 : atom_2 Ω ν (lift_to_extended_index W) = b G.det := by
    rw [show lift_to_extended_index W = fun i => ∑ j, G i j • (E ∘ τ) j from funext hG]
    exact h_reduced_basis_det Ω V b ν _ (E ∘ τ) G (orthogonal_basis.norm_attains_sup_equiv h_orth_basis_2 τ)
  let D : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := Matrix.diagonal fun j => (C (τ j))⁻¹
  have global_presentation_existence_conjecture_trivial : atom_2 Ω ν' (lift_to_extended_index W) = b (G * D).det := by
    have h1 : lift_to_extended_index W = fun i => ∑ j, (G * D) i j • ((fun i => C i • E i) ∘ τ) j := by
      funext i
      rw [hG i]
      refine Finset.sum_congr rfl fun j _ => ?_
      show G' i j • E (τ j) = (G * Matrix.diagonal fun j => (C (τ j))⁻¹) i j • (C (τ j) • E (τ j))
      rw [smul_smul, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (valuation_compat_4 _), mul_one]
    rw [h1]
    exact h_reduced_basis_det Ω V b ν' _ ((fun i => C i • E i) ∘ τ) (G * D) (orthogonal_basis.norm_attains_sup_equiv operator_sum_decomp τ)
  have h_min_spec : G.det ≠ 0 := by
    intro h
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    refine hw0 (funext (Fintype.linearIndependent_iff.mp (basis_linear_independent_and_spans W).1 w ?_))
    simp_rw [hG, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun hw j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
    rw [hj, zero_smul]
  have hbG : b G.det ≠ 0 := (Valuation.ne_zero_iff b).mpr h_min_spec
  have hP : ∀ j ∈ Finset.univ, b (C (τ j))⁻¹ ≠ 0 := fun j _ =>
    (Valuation.ne_zero_iff b).mpr (inv_ne_zero (valuation_compat_4 _))
  unfold drop
  rw [hv1, global_presentation_existence_conjecture_trivial, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, log_mul_nonneg hbG
    (Finset.prod_ne_zero_iff.mpr hP), valuation_finset_prod_reduced_basis_valuation _ _ hP]
  simp only [map_inv₀, valuation_inv_reduced_basis_valuation, Finset.sum_neg_distrib, sub_add_cancel_left, neg_neg]
  exact Equiv.sum_comp τ fun i => neg_log (b (C i))

end monotone_sequence_condition

open monotone_sequence_condition in
theorem prop_a_implies_b_implies_c_holds : box_twist_len_implies_extended_basis_chain := by
  intro _ h_reduced_basis_det Ω V _ _ _ b ν ν' W hν hν'
  obtain ⟨r, e, transcendence_linear_dependence_from_unique_derivation, transcendence⟩ := hν
  obtain ⟨r', f, bilinear_form_sub_left, h_bilinear⟩ := hν'
  obtain rfl : r' = r := (has_orthogonal_basis.finrank_eq_span_dim h_bilinear bilinear_form_sub_left).symm.trans (has_orthogonal_basis.finrank_eq_span_dim transcendence transcendence_linear_dependence_from_unique_derivation)
  obtain ⟨E, C, hE, h_orth_basis_2, operator_sum_decomp⟩ := loc_finite_support r' e f transcendence h_bilinear (bilinear_form_sub_left.trans transcendence_linear_dependence_from_unique_derivation.symm)
  exact ⟨r', E, C, hE.trans transcendence_linear_dependence_from_unique_derivation, h_orth_basis_2, operator_sum_decomp, drop_valuation_formula h_reduced_basis_det (hE.trans transcendence_linear_dependence_from_unique_derivation) h_orth_basis_2 operator_sum_decomp⟩

end bounded_height_framework.reduced_basis_valuation
