import Proofs.witt_vector_coefficient_2
import Proofs.weight_predicate_ideal

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.algebraic_independence_bounding
open witt_vector_height_assembly.step_finite_decomposition.weight_predicate_ideal

section Key
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

private def recursive_mvpoly_def (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : witt_vector_family p ι Ω)
    (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) : MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) Ω :=
  if v.1.1 ∈ T then X v - C (witt_eval_coeff (m := m) x v)
  else witt_aeval_on_finset T x (witt_coefficient_extraction_witt_vector_approximation_2 (m := m) ρ v.1.1 v.1.2)

omit [Fact p.Prime] in
private theorem eval_of_truncated_polynomial (T : Finset ι) (x : witt_vector_family p ι Ω) (q : number_field_height_closure.witt_polynomial_ring K
    (m + 1) ι) :
    eval (witt_eval_coeff x) (witt_aeval_on_finset T x q) = ev K (fun _ : ι => m + 1) x q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [witt_aeval_on_finset, ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [witt_aeval_on_finset, ev, aeval_X]
    split_ifs <;> simp [witt_eval_coeff]

omit [Fact p.Prime] in
private theorem on_X (T : Finset ι) (x : witt_vector_family p ι Ω) (u : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    witt_aeval_on_finset (K := K) T x (X u) = if u.1.1 ∈ T then C (witt_eval_coeff x u) else X u :=
  aeval_X _ _

omit [Fact p.Prime] in
private theorem pderiv_of_truncated_polynomial_in_T (T : Finset ι) (x : witt_vector_family p ι Ω)
    (q : number_field_height_closure.witt_polynomial_ring K (m + 1) ι) {w : tree_node_tree_pullback_submodule fun _ : ι => m + 1} (hw : w.1.1 ∈ T) :
    pderiv w (witt_aeval_on_finset T x q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [witt_aeval_on_finset, MvPolynomial.algebraMap_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero, on_X]
    split_ifs with hu
    · simp
    · have : u ≠ w := fun h => hu (h ▸ hw)
      simp [pderiv_X, this.symm]

omit [Fact p.Prime] in
private theorem pderiv_of_truncated_polynomial_not_in_T (T : Finset ι) (x : witt_vector_family p ι Ω)
    (q : number_field_height_closure.witt_polynomial_ring K (m + 1) ι) {w : tree_node_tree_pullback_submodule fun _ : ι => m + 1} (hw : w.1.1 ∉ T) :
    pderiv w (witt_aeval_on_finset T x q) = witt_aeval_on_finset T x (pderiv w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [witt_aeval_on_finset, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, on_X]
    congr 1
    rw [pderiv_X]
    by_cases huw : u = w
    · subst huw
      simp [hw]
    · rw [Pi.single_eq_of_ne huw, map_zero]
      split_ifs
      · simp
      · rw [pderiv_X, Pi.single_eq_of_ne huw]

omit [DecidableEq ι] in
private theorem coeff_witt_map_determined_by_low_terms {S : Type} [CommRing S] [Algebra K S] {y y' : witt_vector_family p ι S} {j : ℕ}
    (h : ∀ l, ∀ j' ≤ j, (y l).coeff j' = (y' l).coeff j') (F : MvPolynomial ι (WittVector p K)) :
    (number_field_height_closure.witt_eval_hom_number_field_height_closure p K y F).coeff j = (number_field_height_closure.witt_eval_hom_number_field_height_closure p K y' F).coeff j := by
  have key : WittVector.truncate (p := p) (j + 1) (number_field_height_closure.witt_eval_hom_number_field_height_closure p K y F) =
      WittVector.truncate (j + 1) (number_field_height_closure.witt_eval_hom_number_field_height_closure p K y' F) := by
    simp only [number_field_height_closure.witt_eval_hom_number_field_height_closure, coe_eval₂Hom]
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    congr 1
    funext l
    exact TruncatedWittVector.ext fun i => by
      simp [WittVector.coeff_truncate, h l i (Nat.lt_succ_iff.1 i.2)]
  have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

omit [DecidableEq ι] in
private theorem pderiv_of_witt_coeff_vanishes (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι)
    {j : ℕ} (w : tree_node_tree_pullback_submodule fun _ : ι => m + 1) (h : j < w.1.2) :
    pderiv w (witt_coefficient_extraction_witt_vector_approximation_2 (m := m) ρ i j) = 0 := by
  classical
  set ψ : number_field_height_closure.witt_polynomial_ring K (m + 1) ι →ₐ[K] number_field_height_closure.witt_polynomial_ring K (m + 1) ι := aeval
      fun u => if u = w then 0 else X u
  have hψ : ∀ q, pderiv w (ψ q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a u ha =>
      rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
      simp only [ψ, aeval_X]
      split_ifs with hu
      · simp
      · simp [pderiv_X, Pi.single_eq_of_ne hu]
  have hfix : ψ (witt_coefficient_extraction_witt_vector_approximation_2 (m := m) ρ i j) = witt_coefficient_extraction_witt_vector_approximation_2 (m := m) ρ i j := by
    have e1 : ψ (witt_coefficient_extraction_witt_vector_approximation_2 (m := m) ρ i j) = (WittVector.map ψ.toRingHom
        (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => m + 1) K) (ρ i))).coeff j := by
      rw [WittVector.map_coeff]; rfl
    have e2 : WittVector.map ψ.toRingHom (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p
        (fun _ : ι => m + 1) K) (ρ i)) =
        number_field_height_closure.witt_eval_hom_number_field_height_closure p K
            (fun l => WittVector.map ψ.toRingHom (teichm_ller_lift p (fun _ : ι => m + 1) K l))
          (ρ i) := by
      simp only [number_field_height_closure.witt_eval_hom_number_field_height_closure, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      refine RingHom.ext fun c => WittVector.ext fun n => ?_
      simp only [RingHom.comp_apply, WittVector.map_coeff]
      exact ψ.commutes _
    rw [e1, e2, witt_coefficient_extraction_witt_vector_approximation_2]
    refine coeff_witt_map_determined_by_low_terms (fun l j' hj' => ?_) _
    rw [WittVector.map_coeff]
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    split_ifs with h1
    · change ψ (X _) = X _
      simp only [ψ]
      erw [aeval_X]
      rw [ite_eq_right]
      intro heq
      have := congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => v.1.2) heq
      simp only at this
      omega
    · simp
  rw [← hfix, hψ]

private theorem jacobian_determinant_nonzero_number_field_approximation_and_witt_vectors [CharP K p] [Fintype ι] [Fintype (tree_node_tree_pullback_submodule fun _ : ι => m + 1)]
    [DecidableEq (tree_node_tree_pullback_submodule fun _ : ι => m + 1)] (derivation_bound : derivative_power_identity)
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
    (x : witt_vector_family p ι Ω)
    (jacobian_nondegenerate : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0)) :
    (Matrix.of fun v w : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) =>
      eval (witt_eval_coeff x) (pderiv w (recursive_mvpoly_def T ρ x v))).det ≠ 0 := by
  set M := Matrix.of fun v w : (tree_node_tree_pullback_submodule fun _ : ι => m + 1) =>
    eval (witt_eval_coeff x) (pderiv w (recursive_mvpoly_def T ρ x v)) with hM
  have h_module_ext : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hT : ∀ v w : (tree_node_tree_pullback_submodule fun _ : ι => m + 1), v.1.1 ∈ T → M v w = if v = w then 1 else 0 := by
    intro v w boolean_component_weight
    simp [hM, recursive_mvpoly_def, boolean_component_weight, pderiv_X, Pi.single_apply]
  have hN : ∀ v w : (tree_node_tree_pullback_submodule fun _ : ι => m + 1), v.1.1 ∉ T → M v w = if w.1.1 ∈ T then 0 else
      ev K (fun _ : ι => m + 1) x (pderiv w (witt_coefficient_extraction_witt_vector_approximation_2 (m := m) ρ v.1.1 v.1.2)) := by
    intro v w boolean_component_weight
    simp only [hM, Matrix.of_apply, recursive_mvpoly_def, ite_eq_right boolean_component_weight]
    split_ifs with hw
    · rw [pderiv_of_truncated_polynomial_in_T T x _ hw, map_zero]
    · rw [pderiv_of_truncated_polynomial_not_in_T T x _ hw, eval_of_truncated_polynomial]
  let b : (tree_node_tree_pullback_submodule fun _ : ι => m + 1) → ℕ := fun v => 2 * (m - v.1.2) + if v.1.1 ∈ T then 1 else 0
  have h_pos_zero_two : ∀ v : (tree_node_tree_pullback_submodule fun _ : ι => m + 1), v.1.2 ≤ m := fun v => Nat.lt_succ_iff.1 v.2
  have hbt : M.BlockTriangular b := by
    intro v w hvw
    by_cases boolean_component_weight : v.1.1 ∈ T
    · rw [hT v w boolean_component_weight, ite_eq_right]
      rintro rfl
      exact lt_irrefl _ hvw
    · rw [hN v w boolean_component_weight]
      split_ifs with hw
      · rfl
      · have : v.1.2 < w.1.2 := by
          simp only [b, ite_eq_right boolean_component_weight, ite_eq_right hw] at hvw
          have := h_pos_zero_two v; have := h_pos_zero_two w
          omega
        rw [pderiv_of_witt_coeff_vanishes ρ v.1.1 w this, map_zero]
  rw [hbt.det, Finset.prod_ne_zero_iff]
  intro k hk
  let jacobian_determinant_analytic_properties_cover_refinement : Matrix {l // l ∉ T} {l // l ∉ T} Ω := Matrix.of fun i l =>
    aeval (fun l => (x l).coeff 0) (pderiv l.1 ((ρ i.1).map WittVector.constantCoeff))
  have h_extra_13 : jacobian_determinant_analytic_properties_cover_refinement.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu
    have := jacobian_nondegenerate.2 (fun l => if h : l ∈ T then 0 else u ⟨l, h⟩) (fun l hl => by simp [hl])
      (fun i hi => by
        have e := congrFun hu0 ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, jacobian_determinant_analytic_properties_cover_refinement, Matrix.of_apply, Pi.zero_apply] at e
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← e]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [l.2, mul_comm])
    funext l
    simpa [l.2] using congrFun this l.1
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hk
  have hb : ∀ v, b v = b v₀ → (v.1.1 ∈ T ↔ v₀.1.1 ∈ T) ∧ v.1.2 = v₀.1.2 := by
    intro v boolean_component_weight
    have h1 := h_pos_zero_two v
    have h2 := h_pos_zero_two v₀
    simp only [b] at boolean_component_weight
    by_cases h : v.1.1 ∈ T <;> by_cases h' : v₀.1.1 ∈ T <;> simp [h, h'] at boolean_component_weight ⊢ <;> omega
  by_cases h₀ : v₀.1.1 ∈ T
  · have h1 : M.toSquareBlock b (b v₀) = 1 := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply,
        hT _ _ ((hb v.1 v.2).1.2 h₀), Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · set L := v₀.1.2
    have hL : L < m + 1 := v₀.2
    have boolean_component_weight : ∀ v : {a // b a = b v₀}, v.1.1.1 ∉ T ∧ v.1.1.2 = L := fun v =>
      ⟨fun h => h₀ ((hb v.1 v.2).1.1 h), (hb v.1 v.2).2⟩
    have hbl : ∀ l : ι, l ∉ T → b ⟨(l, L), hL⟩ = b v₀ := by
      intro l hl
      simp [b, hl, h₀, L]
    let e : {a // b a = b v₀} ≃ {l // l ∉ T} :=
      { toFun := fun v => ⟨v.1.1.1, (boolean_component_weight v).1⟩
        invFun := fun l => ⟨⟨(l.1, L), hL⟩, hbl l.1 l.2⟩
        left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl (boolean_component_weight v).2.symm))
        right_inv := fun l => rfl }
    have : ExpChar Ω p := ExpChar.prime (Fact.out)
    have hq : M.toSquareBlock b (b v₀) = (jacobian_determinant_analytic_properties_cover_refinement.map (iterateFrobenius Ω p L)).submatrix e e := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.map_apply, iterateFrobenius_def]
      rw [hN v.1 w.1 (boolean_component_weight v).1, ite_eq_right (boolean_component_weight w).1]
      obtain ⟨⟨⟨i, j⟩, hj⟩, hvb⟩ := v
      obtain ⟨⟨⟨l, j'⟩, hj'⟩, hwb⟩ := w
      obtain rfl : j = L := (boolean_component_weight ⟨_, hvb⟩).2
      obtain rfl : j' = L := (boolean_component_weight ⟨_, hwb⟩).2
      exact derivation_bound p m K Ω ι ρ x i l _ hj
    rw [hq, Matrix.det_submatrix_equiv_self,
      show jacobian_determinant_analytic_properties_cover_refinement.map (iterateFrobenius Ω p L) = (iterateFrobenius Ω p L).mapMatrix jacobian_determinant_analytic_properties_cover_refinement from rfl,
      ← RingHom.map_det]
    exact fun h => h_extra_13 ((iterateFrobenius Ω p L).injective (by rw [h, map_zero]))

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
private theorem existence_nonvanishing_factor_outside_T [CharP K p] [Fintype ι] (derivation_bound : derivative_power_identity)
    (h_weight_le_submodule : mvdurfee_main_prop) (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p K)) (x : witt_vector_family p ι Ω)
    (q_exists : ∀ i ∉ T, number_field_height_closure.witt_vector_prefix_eq (m + 1) (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (ρ i)) 0)
    (jacobian_nondegenerate : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0))
    (hInj : Function.Injective (ev K (fun _ : T => m + 1) fun l => x l))
    (f : number_field_height_closure.witt_polynomial_ring K (m + 1) ι) (hf : ev K (fun _ : ι => m + 1) x f = 0) :
    ∃ s : number_field_height_closure.witt_polynomial_ring K (m + 1) ι, ev K (fun _ : ι => m + 1) x s ≠ 0 ∧ s * f ∈ Ideal.span
      {g | ∃ i ∉ T, ∃ j < m + 1,
        g = (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => m + 1) K) (ρ i)).coeff j} := by
  classical
  set V := tree_node_tree_pullback_submodule fun _ : ι => m + 1
  have : Fintype V := Fintype.ofInjective (fun v : V => (v.1.1, (⟨v.1.2, v.2⟩ : Fin (m + 1))))
    (fun v w h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))
  set G := {g | ∃ i ∉ T, ∃ j < m + 1,
    g = (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => m + 1) K) (ρ i)).coeff j}
  obtain ⟨s₀, hs₀, hmul⟩ := jacobian_nonvanishing_implies_ideal_membership (recursive_mvpoly_def (m := m) T ρ x) (witt_eval_coeff x)
    (fun v => by
      unfold recursive_mvpoly_def
      split_ifs with h
      · simp
      · rw [eval_of_truncated_polynomial, witt_coefficient_extraction_witt_vector_approximation_2, wit_vector_ev_coeff_commute x (ρ v.1.1) v.2]
        simpa using q_exists v.1.1 h v.1.2 v.2)
    (jacobian_determinant_nonzero_number_field_approximation_and_witt_vectors derivation_bound T ρ x jacobian_nondegenerate)
  set σ : MvPolynomial V Ω →ₐ[Ω] MvPolynomial V Ω :=
    aeval fun v => if v.1.1 ∈ T then C (witt_eval_coeff (m := m) x v) else X v
  have h_phi_2 : ∀ q : number_field_height_closure.witt_polynomial_ring K (m + 1) ι, σ (witt_aeval_on_finset T x q) =
      witt_aeval_on_finset T x q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [witt_aeval_on_finset, MvPolynomial.algebraMap_apply, σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [witt_aeval_on_finset, aeval_X, σ]
      split_ifs with h <;> simp [h]
  have witt_eval_invariant : ∀ q, eval (witt_eval_coeff x) (σ q) = eval (witt_eval_coeff x) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [aeval_X, σ]
      split_ifs <;> simp
  refine h_weight_le_submodule p m K Ω ι T x hInj G f (σ s₀) (by rwa [witt_eval_invariant]) ?_
  have h1 := hmul (witt_aeval_on_finset T x f) (by rw [eval_of_truncated_polynomial, hf])
  have h2 : σ (s₀ * witt_aeval_on_finset T x f) ∈ Ideal.map σ (Ideal.span (Set.range
      (recursive_mvpoly_def (m := m) T ρ x))) := Ideal.mem_map_of_mem _ h1
  rw [map_mul, h_phi_2, Ideal.map_span] at h2
  refine (Ideal.span_le.2 ?_) h2
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  unfold recursive_mvpoly_def
  split_ifs with h
  · simp [σ, h]
  · rw [h_phi_2]
    exact Ideal.subset_span ⟨_, ⟨v.1.1, h, v.1.2, v.2, rfl⟩, rfl⟩

end Key

theorem main_result_18 : main_implication_chain_number_field_approximation_and_witt_vectors_3 := by
  intro derivation_bound h_weight_le_submodule h_hypothesis_2 p _ m K Ω ι κ _ _ _ _ _ _ T ρ x J q_exists jacobian_nondegenerate hInj h_w_exists t
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set ρ' : ι → MvPolynomial ι (WittVector p Ω) :=
    fun i => (ρ i).map (WittVector.map (algebraMap K Ω)) with h_one_le_rho
  have hcc : (WittVector.constantCoeff).comp (WittVector.map (algebraMap K Ω)) =
      (algebraMap K Ω).comp (WittVector.constantCoeff : WittVector p K →+* K) := by
    ext w
    simp [WittVector.map_coeff]
  have e : ∀ i, (ρ' i).map WittVector.constantCoeff =
      ((ρ i).map WittVector.constantCoeff).map (algebraMap K Ω) := by
    intro i
    simp only [ρ', MvPolynomial.map_map, hcc]
  have h1 : ∀ i ∉ T, number_field_height_closure.witt_vector_prefix_eq (m + 1) (eval x (ρ' i)) 0 := fun i hi => by
    simpa [ρ', number_field_height_closure.witt_eval_hom_number_field_height_closure, MvPolynomial.eval_map] using q_exists i hi
  have h2 : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => (ρ' i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) := by
    refine ⟨fun i hi => ?_, fun v boolean_component_weight existence_of_differentiable_determinant_function => jacobian_nondegenerate.2 v boolean_component_weight fun i hi => ?_⟩
    · dsimp only
      rw [e, MvPolynomial.aeval_map_algebraMap]
      exact jacobian_nondegenerate.1 i hi
    · have := existence_of_differentiable_determinant_function i hi
      simpa [e, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] using this
  have h3 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ' i))).coeff 0 * J l k = 0 := fun i hi k => by
    simpa [ρ', MvPolynomial.pderiv_map, MvPolynomial.eval_map, number_field_height_closure.witt_eval_hom_number_field_height_closure] using h_w_exists i hi k
  obtain ⟨x', h_jacobian_comp, prod_in_weight_submodule⟩ := h_hypothesis_2 p m t Ω ι κ T ρ' x J h1 h2 h3
  refine ⟨x', h_jacobian_comp, fun f hf => ?_⟩
  obtain ⟨s, hs, approximation_bound_transfer⟩ := existence_nonvanishing_factor_outside_T derivation_bound h_weight_le_submodule T ρ x q_exists jacobian_nondegenerate hInj f hf
  have hle : Ideal.span {g | ∃ i ∉ T, ∃ j < m + 1,
      g = (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => m + 1) K) (ρ i)).coeff j} ≤
      (single_weight_ideal (p := p) (m := m) t).comap (ev K (fun _ : ι => m + 1) x').toRingHom := by
    rw [Ideal.span_le]
    rintro g ⟨i, hi, j, hj, rfl⟩
    change weighted_homogeneous_support_condition p m t (ev K (fun _ : ι => m + 1) x' _)
    rw [wit_vector_ev_coeff_commute x' (ρ i) hj]
    have := prod_in_weight_submodule i hi j (by omega)
    convert this using 2
    simp only [ρ', number_field_height_closure.witt_eval_hom_number_field_height_closure, coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
  have hmem : weighted_homogeneous_support_condition p m t (ev K (fun _ : ι => m + 1) x' (s * f)) := hle approximation_bound_transfer
  rw [map_mul] at hmem
  refine weighted_homogeneous_support_condition.almost_leq_of_scaled ?_ hmem
  rw [constant_coeff_ev_witt_vector h_jacobian_comp]
  exact hs

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
