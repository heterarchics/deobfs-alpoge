import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

noncomputable section

namespace matrix_quadratic_form_bounds.group_action_height_bounds

open Matrix Complex

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}

private theorem differentiable_on_finite_product {ι : Type*} (u : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ u, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem differentiable_on_determinant {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) :
    DifferentiableOn ℂ (fun x => (M x).det) s := by
  simp_rw [det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (differentiable_on_finite_product _ fun i _ => hM _ _)

omit [DecidableEq n] in
private theorem matrix_product_differentiable_on {M N : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s)
    (hN : ∀ i j, DifferentiableOn ℂ (fun x => N x i j) s) (i j : n) :
    DifferentiableOn ℂ (fun x => (M x * N x) i j) s := by
  simp_rw [mul_apply]
  exact DifferentiableOn.fun_sum fun l _ => (hM i l).mul (hN l j)

private theorem inverse_matrix_differentiable_on {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) (hd : ∀ x ∈ s, (M x).det ≠ 0)
    (i j : n) : DifferentiableOn ℂ (fun x => (M x)⁻¹ i j) s := by
  have hinv : ∀ x, (M x)⁻¹ i j = ((M x).det)⁻¹ * ((M x).updateRow j (Pi.single i 1)).det := by
    intro x
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp_rw [hinv]
  refine ((differentiable_on_determinant hM).inv hd).mul (differentiable_on_determinant fun a b => ?_)
  by_cases hab : a = j
  · simp [updateRow_apply, hab]
  · simpa [updateRow_apply, hab] using hM a b

end Calculus

variable {g : ℕ}

private theorem affine_matrix_map_differentiable_on_set (P Q : triplet_structure g) (S : Set (Fin g → Fin g → ℂ))
    (i j : Fin g) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (P * of τ + Q) i j) S := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  exact Differentiable.differentiableOn (by fun_prop)

section Action

variable (hL : symplectic_action_axiom)
include hL

private theorem group_action_preserves_subset (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : multiplicative_action_instance γ.1 τ ∈ symm_implies g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem action_composition_group_action_height_bounds_2 (δ γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (δ * γ).1 τ = multiplicative_action_instance δ.1 (multiplicative_action_instance γ.1 τ) := by
  have hm : omega_is_good (δ * γ).1 = omega_is_good δ.1 * omega_is_good γ.1 := by
    simpa [omega_is_good] using Matrix.map_mul (f := Int.castRingHom ℚ) (L := δ.1) (M := γ.1)
  simp only [(hL g).1]
  rw [hm]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).2.2 _ ((hL g).2.1 δ).1

private theorem denominator_det_nonzero (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : (den γ.1 τ).det ≠ 0 :=
  (((hL g).2.1 γ).2 τ hτ).1

private theorem den_cocycle_identity (δ γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    den (δ * γ).1 τ = den δ.1 (multiplicative_action_instance γ.1 τ) * den γ.1 τ :=
  (((hL g).2.1 γ).2 τ hτ).2 δ

end Action

private def poincare_series_term (k : ℕ) (h : triplet_structure g → ℂ) (γ : multiplicative_submultiplicative g) (τ : triplet_structure g) : ℂ :=
  h (multiplicative_action_instance γ.1 τ) / (den γ.1 τ).det ^ k

section section_name_93

variable (hL : symplectic_action_axiom) {k : ℕ} {h : triplet_structure g → ℂ}
include hL

private theorem poincare_term_cocycle_relation (γ δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    poincare_series_term k h γ (multiplicative_action_instance δ.1 τ) = (den δ.1 τ).det ^ k * poincare_series_term k h (γ * δ) τ := by
  have h₁ := denominator_det_nonzero hL δ hτ
  have h₂ := denominator_det_nonzero hL γ (group_action_preserves_subset hL δ hτ)
  rw [poincare_series_term, poincare_series_term, action_composition_group_action_height_bounds_2 hL γ δ hτ, den_cocycle_identity hL γ δ hτ, det_mul, mul_pow]
  field_simp

private theorem poincare_term_left_invariant {Γ' : Subgroup (multiplicative_submultiplicative g)} (hh : modular_form_structure Γ' k h) {η : multiplicative_submultiplicative g} (hη : η ∈ Γ')
    (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : poincare_series_term k h (η * γ) τ = poincare_series_term k h γ τ := by
  have h₁ := denominator_det_nonzero hL γ hτ
  have h₂ := denominator_det_nonzero hL η (group_action_preserves_subset hL γ hτ)
  rw [poincare_series_term, poincare_series_term, action_composition_group_action_height_bounds_2 hL η γ hτ, hh.inv η hη _ (group_action_preserves_subset hL γ hτ), den_cocycle_identity hL η γ hτ,
    det_mul, mul_pow]
  field_simp

private theorem poincare_term_vanishing {γ : multiplicative_submultiplicative g} {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    poincare_series_term k h γ τ = 0 ↔ h (multiplicative_action_instance γ.1 τ) = 0 := by
  simp [poincare_series_term, denominator_det_nonzero hL γ hτ]

private theorem poincare_term_differentiable_on {Γ' : Subgroup (multiplicative_submultiplicative g)} (hh : modular_form_structure Γ' k h) (γ : multiplicative_submultiplicative g) :
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => poincare_series_term k h γ (of τ))
      {τ | of τ ∈ symm_implies g} := by
  have hd : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | of τ ∈ symm_implies g}, (den γ.1 (of τ)).det ≠ 0 :=
    fun τ hτ => denominator_det_nonzero hL γ hτ
  have hden : ∀ i j, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => den γ.1 (of τ) i j)
      {τ | of τ ∈ symm_implies g} := fun i j => affine_matrix_map_differentiable_on_set _ _ _ i j
  have hact : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => fun i j => multiplicative_action_instance γ.1 (of τ) i j)
      {τ | of τ ∈ symm_implies g} := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact matrix_product_differentiable_on (fun a b => affine_matrix_map_differentiable_on_set _ _ _ a b)
      (inverse_matrix_differentiable_on hden hd) i j
  have hcomp : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => h (multiplicative_action_instance γ.1 (of τ)))
      {τ | of τ ∈ symm_implies g} :=
    hh.holo.comp hact fun τ hτ => group_action_preserves_subset hL γ hτ
  have house_pow_le_pow_house : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (den γ.1 (of τ)).det ^ k)
      {τ | of τ ∈ symm_implies g} := (differentiable_on_determinant hden).pow k
  simp_rw [poincare_series_term, div_eq_mul_inv]
  exact hcomp.mul (house_pow_le_pow_house.inv fun τ hτ => pow_ne_zero _ (hd τ hτ))

private theorem poincare_term_growth_bound {Γ' : Subgroup (multiplicative_submultiplicative g)} (hh : modular_form_structure Γ' k h) (γ γ₀ : multiplicative_submultiplicative g) {c : ℝ}
    (hc : 0 < c) : ∃ C : ℝ, ∀ τ ∈ symm_implies g,
      (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
        ‖poincare_series_term k h γ (multiplicative_action_instance γ₀.1 τ)‖ ≤ C * ‖(den γ₀.1 τ).det‖ ^ k := by
  obtain ⟨C, hC⟩ := hh.bdd (γ * γ₀) c hc
  refine ⟨C, fun τ hτ hy => ?_⟩
  have h₁ := hC τ hτ hy
  rw [den_cocycle_identity hL γ γ₀ hτ, det_mul, norm_mul, mul_pow, action_composition_group_action_height_bounds_2 hL γ γ₀ hτ] at h₁
  have hpos : 0 < ‖(den γ.1 (multiplicative_action_instance γ₀.1 τ)).det‖ ^ k :=
    pow_pos (norm_pos_iff.2 (denominator_det_nonzero hL γ (group_action_preserves_subset hL γ₀ hτ))) k
  rw [poincare_series_term, norm_div, norm_pow, div_le_iff₀ hpos]
  linarith

end section_name_93

end matrix_quadratic_form_bounds.group_action_height_bounds

open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.group_action_height_bounds Complex in
theorem matrix_quadratic_form_bounds.group_action_height_bounds.symplectic_action_implies_finite_index_transfer : matrix_quadratic_form_bounds.symplectic_action_axiom → matrix_quadratic_form_bounds.finite_index_zero_locus_transfer := by
  intro hL g Γ Γ' k h hfin hh
  classical
  have := hfin
  let _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Fintype.ofFinite _
  let rep : Γ ⧸ Γ'.subgroupOf Γ → multiplicative_submultiplicative g := fun q => ((Quotient.out q : Γ) : multiplicative_submultiplicative g)⁻¹
  have key : ∀ (x : Γ) (τ : triplet_structure g), τ ∈ symm_implies g →
      poincare_series_term k h (rep (x : Γ ⧸ Γ'.subgroupOf Γ)) τ = poincare_series_term k h (x : multiplicative_submultiplicative g)⁻¹ τ := by
    intro x τ hτ
    obtain ⟨η, hη⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) x
    have eta_bound : ((η : Γ) : multiplicative_submultiplicative g)⁻¹ ∈ Γ' := Γ'.inv_mem (Subgroup.mem_subgroupOf.1 η.2)
    simp only [rep]
    rw [hη, Subgroup.coe_mul, mul_inv_rev]
    exact poincare_term_left_invariant hL hh eta_bound _ hτ
  refine ⟨fun τ => ∏ q, poincare_series_term k h (rep q) τ, ⟨k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ), ?_, ?_, ?_⟩, ?_⟩
  · exact differentiable_on_finite_product _ fun q _ => poincare_term_differentiable_on hL hh (rep q)
  · intro δ hδ τ hτ
    let d : Γ := ⟨δ, hδ⟩
    calc ∏ q, poincare_series_term k h (rep q) (multiplicative_action_instance δ.1 τ)
        = ∏ q, (den δ.1 τ).det ^ k * poincare_series_term k h (rep (d⁻¹ • q)) τ := by
          refine Finset.prod_congr rfl fun q _ => ?_
          rw [poincare_term_cocycle_relation hL (rep q) δ hτ]
          have hq : d⁻¹ • q = ((d⁻¹ * Quotient.out q : Γ) : Γ ⧸ Γ'.subgroupOf Γ) := by
            conv_lhs => rw [← QuotientGroup.out_eq' q]
            exact MulAction.Quotient.smul_mk _ _ _
          rw [hq, key _ τ hτ]
          congr 2
          simp [rep, d]
      _ = (den δ.1 τ).det ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) *
            ∏ q, poincare_series_term k h (rep q) τ := by
          have dg_deg_bot_eq : ∏ q, poincare_series_term k h (rep (d⁻¹ • q)) τ = ∏ q, poincare_series_term k h (rep q) τ :=
            Fintype.prod_equiv (MulAction.toPerm d⁻¹) _ _ fun q => rfl
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, dg_deg_bot_eq]
  · intro γ₀ c hc
    choose C hC using fun q => poincare_term_growth_bound hL hh (rep q) γ₀ hc
    refine ⟨∏ q, C q, fun τ hτ hy => ?_⟩
    rw [norm_prod]
    calc ∏ q, ‖poincare_series_term k h (rep q) (multiplicative_action_instance γ₀.1 τ)‖
        ≤ ∏ q, (C q * ‖(den γ₀.1 τ).det‖ ^ k) :=
          Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => hC q τ hτ hy
      _ = (∏ q, C q) * ‖(den γ₀.1 τ).det‖ ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  · intro τ hτ
    simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨rep q, Γ.inv_mem (Quotient.out q).2, (poincare_term_vanishing hL hτ).1 hq⟩
    · rintro ⟨γ, hγ, h₀⟩
      refine ⟨(((⟨γ, hγ⟩ : Γ)⁻¹ : Γ) : Γ ⧸ Γ'.subgroupOf Γ), ?_⟩
      rw [key _ τ hτ, poincare_term_vanishing hL hτ]
      simpa using h₀
