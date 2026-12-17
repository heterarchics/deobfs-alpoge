module
public import Proofs.derivation_height_nonvanishing
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable (S : number_field_setup)

private theorem height_aeval {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, bounded_height_number_field_structure b (f i)) : bounded_height_number_field_structure (a + a * b) (aeval f P) :=
  (bounded_poly_closure_properties_holds σ τ a b P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (hP : bounded_height_number_field_structure a P) :
    bounded_height_number_field_structure b P :=
  (bounded_poly_closure_properties_holds σ σ a b P P).1 hab hP

private theorem poly_variable_degree_bound {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : bounded_height_number_field_structure b (X i : MvPolynomial σ ℤ) :=
  poly_degree_monotone_algebraic_independence_bounding hb ((bounded_poly_closure_properties_holds σ σ b b (X i) (X i)).2.2.1 i)

private theorem aeval_aeval_commute_bounded_dependence_approximation {σ τ B : Type} [CommRing B] (F : σ → MvPolynomial τ ℤ) (y : τ → B)
    (P : MvPolynomial σ ℤ) : aeval y (aeval F P) = aeval (fun i => aeval y (F i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aeval_law_eq_polynomial_eval {R : Type} [CommRing R] [Algebra S.k R] {θ : S.k} {j : Fin S.G.n} {l : Fin (S.r + 1)}
    {q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ}
    (hq : aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = S.G.law j l)
    (u v : Fin (S.r + 1) → R) :
    aeval (Sum.elim u v) (S.G.law j l) = aeval (fun o => Option.elim o (algebraMap S.k R θ) (Sum.elim u v)) q := by
  rw [← hq]
  have h := congrArg (fun φ : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ →ₐ[ℤ] R => φ q)
    (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X)
      ((aeval (Sum.elim u v) : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k →ₐ[S.k] R).restrictScalars ℤ))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h
  rw [h]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  rcases o with _ | o <;> simp

theorem compose_group_laws_with_degree_bound {g M : ℕ} {θ : S.k} (hS : S.setup_satisfies_conditions g θ) (h_vec_mul_zero_2 : g ≤ M) (hM : 1 ≤ M) {κ : Type}
    (c : κ → S.E) (A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hA : ∀ l, bounded_height_number_field_structure M (A l))
    (j₀ j₁ j₂ : Fin S.G.n) (root_group_element e int_to_rat_coe v : Fin (S.r + 1) → S.E)
    (cq_ne_zero : ∀ i, int_to_rat_coe i = aeval (Sum.elim e root_group_element) (S.G.law j₀ i))
    (boolean_component_weight : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e int_to_rat_coe) (S.G.law j₁ l')) c) (A m))
    (W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E)
    (hW : ∀ p, W p = Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim root_group_element e))) :
    ∃ U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ,
      (∀ l, bounded_height_number_field_structure (5 * M ^ 4) (U l)) ∧
      (∀ l, ∃ sequence_property_preservation : MvPolynomial (Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ, bounded_height_number_field_structure (5 * M ^ 4) sequence_property_preservation ∧
        aeval W sequence_property_preservation = aeval (Sum.elim e W) (U l)) ∧
      ∀ (R : Type) [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
        (x : Fin (S.r + 1) → R) l,
        aeval (Sum.elim x fun p => algebraMap S.E R (W p)) (U l) =
          aeval (Sum.elim (fun m => aeval (Sum.elim (fun l' =>
            aeval (Sum.elim x fun i => algebraMap S.E R (int_to_rat_coe i)) (S.G.law j₁ l')) fun i => algebraMap S.E R (c i))
              (A m)) fun m => algebraMap S.E R (v m)) (S.G.law j₂ l) := by
  classical
  obtain ⟨_, -, hL⟩ := hS
  choose q hq h_approx_2 using hL
  let message_type : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ := fun p => X (Sum.inr p)
  let local_index_map : Fin S.G.n → Fin (S.r + 1) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun j l u w => aeval (fun o => Option.elim o (message_type none) (Sum.elim u w)) (q j l)
  let nat_equiv_unit_finsupp : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => message_type (some (Sum.inr (Sum.inr l)))
  let xU : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => message_type (some (Sum.inr (Sum.inl l)))
  let mv_poly_def : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => local_index_map j₀ l nat_equiv_unit_finsupp xU
  let denominator_nonzero_modular_units_actions : (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun u m => aeval (Sum.elim u fun i => message_type (some (Sum.inl i))) (A m)
  let index_pair_four_zero_successor := denominator_nonzero_modular_units_actions fun l => local_index_map j₁ l nat_equiv_unit_finsupp mv_poly_def
  let U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => local_index_map j₂ l (denominator_nonzero_modular_units_actions fun l' => local_index_map j₁ l' (fun i => X (Sum.inl i)) mv_poly_def) index_pair_four_zero_successor
  have hq' : ∀ j l, bounded_height_number_field_structure M (q j l) := fun j l => poly_degree_monotone_algebraic_independence_bounding h_vec_mul_zero_2 (hq j l)
  have analyticity_hyp : ∀ {b : ℕ}, 1 ≤ b → ∀ j l u w, (∀ i, bounded_height_number_field_structure b (u i)) → (∀ i, bounded_height_number_field_structure b (w i)) →
      bounded_height_number_field_structure (M + M * b) (local_index_map j l u w) := by
    intro b hb j l u w hu hw
    refine height_aeval (hq' j l) _ fun o => ?_
    rcases o with _ | (i | i)
    · exact poly_variable_degree_bound hb _
    · exact hu i
    · exact hw i
  have haU : ∀ {b : ℕ}, 1 ≤ b → ∀ u, (∀ i, bounded_height_number_field_structure b (u i)) → ∀ m, bounded_height_number_field_structure (M + M * b) (denominator_nonzero_modular_units_actions u m) := by
    intro b hb u hu m
    refine height_aeval (hA m) _ fun o => ?_
    rcases o with i | i
    · exact hu i
    · exact poly_variable_degree_bound hb _
  have bounded_height_all : ∀ i, bounded_height_number_field_structure (M + M * 1) (mv_poly_def i) := fun i =>
    analyticity_hyp le_rfl j₀ i nat_equiv_unit_finsupp xU (fun _ => poly_variable_degree_bound le_rfl _) fun _ => poly_variable_degree_bound le_rfl _
  have hb1 : 1 ≤ M + M * 1 := by omega
  have h1 : ∀ i, bounded_height_number_field_structure (M + M * (M + M * 1)) (local_index_map j₁ i nat_equiv_unit_finsupp mv_poly_def) := fun i =>
    analyticity_hyp hb1 j₁ i nat_equiv_unit_finsupp mv_poly_def (fun _ => poly_variable_degree_bound hb1 _) bounded_height_all
  have h_coeff_eq_11 : ∀ i, bounded_height_number_field_structure (M + M * (M + M * 1)) (local_index_map j₁ i (fun i => X (Sum.inl i)) mv_poly_def) := fun i =>
    analyticity_hyp hb1 j₁ i _ mv_poly_def (fun _ => poly_variable_degree_bound hb1 _) bounded_height_all
  have hb2 : 1 ≤ M + M * (M + M * 1) := by omega
  have h2 : ∀ m, bounded_height_number_field_structure (M + M * (M + M * (M + M * 1))) (index_pair_four_zero_successor m) := haU hb2 _ h1
  have h2' : ∀ m, bounded_height_number_field_structure (M + M * (M + M * (M + M * 1))) (denominator_nonzero_modular_units_actions (fun l' => local_index_map j₁ l' (fun i => X (Sum.inl i)) mv_poly_def) m) :=
    haU hb2 _ h_coeff_eq_11
  have h_growth_bound_17 : 1 ≤ M + M * (M + M * (M + M * 1)) := by omega
  have h3 : ∀ l, bounded_height_number_field_structure (M + M * (M + M * (M + M * (M + M * 1)))) (U l) := fun l => analyticity_hyp h_growth_bound_17 j₂ l _ _ h2' h2
  have hle : M + M * (M + M * (M + M * (M + M * 1))) ≤ 5 * M ^ 4 := by
    have h2 : M ≤ M ^ 2 := by nlinarith
    have h3 : M ^ 2 ≤ M ^ 3 := by nlinarith
    have h4 : M ^ 3 ≤ M ^ 4 := by nlinarith
    nlinarith
  refine ⟨U, fun l => poly_degree_monotone_algebraic_independence_bounding hle (h3 l), fun l => ?_, fun R _ _ _ _ x l => ?_⟩
  · refine ⟨rename (Sum.elim (fun i => some (Sum.inr (Sum.inr i))) id) (U l),
      (bounded_poly_closure_properties_holds _ _ _ 0 (U l) (U l)).2.2.2.2.2.2.2.2.2.1 (poly_degree_monotone_algebraic_independence_bounding hle (h3 l)) _, ?_⟩
    rw [aeval_rename]
    refine congrArg (fun f => aeval f (U l)) (funext fun s => ?_)
    rcases s with i | p
    · simp [hW]
    · rfl
  · set aeval_sum_elim := (aeval (Sum.elim x fun p => algebraMap S.E R (W p)) :
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ →ₐ[ℤ] R)
    have hθ : aeval_sum_elim (message_type none) = algebraMap S.k R θ := by
      simp [aeval_sum_elim, message_type, hW, IsScalarTower.algebraMap_apply S.k S.E R]
    have hF : ∀ j l u w,
        aeval_sum_elim (local_index_map j l u w) = aeval (Sum.elim (fun i => aeval_sum_elim (u i)) fun i => aeval_sum_elim (w i)) (S.G.law j l) := by
      intro j l u w
      rw [aeval_law_eq_polynomial_eval S (h_approx_2 j l)]
      change aeval_sum_elim (aeval _ (q j l)) = _
      rw [aeval_aeval_commute_bounded_dependence_approximation]
      refine congrArg (fun f => aeval f (q j l)) (funext fun o => ?_)
      rcases o with _ | (i | i)
      · exact hθ
      · rfl
      · rfl
    have haF : ∀ u m, aeval_sum_elim (denominator_nonzero_modular_units_actions u m) = aeval (Sum.elim (fun i => aeval_sum_elim (u i)) fun i => algebraMap S.E R (c i)) (A m) := by
      intro u m
      change aeval_sum_elim (aeval _ (A m)) = _
      rw [aeval_aeval_commute_bounded_dependence_approximation]
      refine congrArg (fun f => aeval f (A m)) (funext fun o => ?_)
      rcases o with i | i
      · rfl
      · simp [aeval_sum_elim, message_type, hW]
    have hE : ∀ j l (u w : Fin (S.r + 1) → S.E), aeval (Sum.elim (fun i => algebraMap S.E R (u i))
        fun i => algebraMap S.E R (w i)) (S.G.law j l) = algebraMap S.E R (aeval (Sum.elim u w) (S.G.law j l)) := by
      intro j l u w
      rw [← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (S.G.law j l)) (funext fun s => ?_)
      rcases s with i | i <;> rfl
    have h_map_coe : ∀ i, aeval_sum_elim (mv_poly_def i) = algebraMap S.E R (int_to_rat_coe i) := by
      intro i
      rw [hF, cq_ne_zero i, ← hE]
      refine congrArg (fun f => aeval f (S.G.law j₀ i)) (funext fun s => ?_)
      rcases s with i | i <;> simp [aeval_sum_elim, nat_equiv_unit_finsupp, xU, message_type, hW]
    have hv' : ∀ m, aeval_sum_elim (index_pair_four_zero_successor m) = algebraMap S.E R (v m) := by
      intro m
      rw [haF, boolean_component_weight m, ← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl, Function.comp_apply]
        rw [hF, ← hE]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [aeval_sum_elim, nat_equiv_unit_finsupp, message_type, hW]
        · exact h_map_coe i
      · rfl
    change aeval_sum_elim (local_index_map j₂ l _ index_pair_four_zero_successor) = _
    rw [hF]
    refine congrArg (fun f => aeval f (S.G.law j₂ l)) (funext fun s => ?_)
    rcases s with m | m
    · simp only [Sum.elim_inl]
      rw [haF]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl]
        rw [hF]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [aeval_sum_elim]
        · exact h_map_coe i
      · rfl
    · exact hv' m

end valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
