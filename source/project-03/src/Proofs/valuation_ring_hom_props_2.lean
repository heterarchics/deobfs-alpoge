module
public import Proofs.integral_lift_descent_bounds
public import Proofs.bivariate_eval_deriv

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
namespace valuation_ring_hom_properties_3
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

section main_bad_set_prop_height_bound_main_4
variable {L F : Type} [Field L] [Field F] (z : pointed_stalk_hom L F)

lemma val_eq_phi_on_A_valuation_ring_hom_properties_2 {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [pointed_stalk_hom.val, h]

lemma val_mul_on_A_valuation_ring_hom_properties_2 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_phi_on_A_valuation_ring_hom_properties_2 z (mul_mem ha hb), val_eq_phi_on_A_valuation_ring_hom_properties_2 z ha, val_eq_phi_on_A_valuation_ring_hom_properties_2 z hb, ← map_mul]
  rfl

lemma val_add_on_A_valuation_ring_hom_properties_2 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_phi_on_A_valuation_ring_hom_properties_2 z (add_mem ha hb), val_eq_phi_on_A_valuation_ring_hom_properties_2 z ha, val_eq_phi_on_A_valuation_ring_hom_properties_2 z hb, ← map_add]
  rfl

lemma val_sub_valuation_ring_hom_properties_2 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [val_eq_phi_on_A_valuation_ring_hom_properties_2 z (sub_mem ha hb), val_eq_phi_on_A_valuation_ring_hom_properties_2 z ha, val_eq_phi_on_A_valuation_ring_hom_properties_2 z hb, ← map_sub]
  rfl

lemma val_zero_valuation_ring_hom_properties_2 : z.val 0 = 0 := by
  rw [val_eq_phi_on_A_valuation_ring_hom_properties_2 z (zero_mem z.A)]
  exact map_zero z.φ

lemma val_one_valuation_ring_hom_properties_2 : z.val 1 = 1 := by
  rw [val_eq_phi_on_A_valuation_ring_hom_properties_2 z (one_mem z.A)]
  exact map_one z.φ

lemma val_finset_sum_valuation_ring_hom_properties_2 {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_zero_valuation_ring_hom_properties_2, (zero_mem z.A)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add_on_A_valuation_ring_hom_properties_2 z h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma val_ne_zero_imp_ne_zero {a : L} (h : z.val a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, val_zero_valuation_ring_hom_properties_2])

lemma val_inv_valuation_ring_hom_properties_2 {a : L} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have h1 : z.val a * z.val a⁻¹ = 1 := by
    rw [← val_mul_on_A_valuation_ring_hom_properties_2 z ha hi, mul_inv_cancel₀ (val_ne_zero_imp_ne_zero z h0), val_one_valuation_ring_hom_properties_2]
  exact eq_inv_of_mul_eq_one_right h1
lemma val_pow_valuation_ring_hom_properties_2 {a : L} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => simp [val_one_valuation_ring_hom_properties_2]
  | succ n ih => rw [pow_succ, val_mul_on_A_valuation_ring_hom_properties_2 z (pow_mem ha n) ha, ih, pow_succ]
end main_bad_set_prop_height_bound_main_4

section rational_value_counting_bound
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : morphism_group F K}
  {φ : O.1 →+* F} (hφ : ∀ f : O.1, φ f = branch_scalar O f)
include hφ

lemma val_mul_valuation_ring_hom_properties_2 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    branch_scalar O (a * b) = branch_scalar O a * branch_scalar O b := by
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

lemma val_add_valuation_ring_hom_properties_2 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    branch_scalar O (a + b) = branch_scalar O a + branch_scalar O b := by
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

lemma val_sub_alt {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    branch_scalar O (a - b) = branch_scalar O a - branch_scalar O b := by
  rw [← hφ ⟨a - b, sub_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_sub]
  rfl

lemma admissible_family_coefficient_ring_hom_zero : branch_scalar O 0 = 0 := by
  rw [← hφ ⟨0, (zero_mem O.1)⟩]
  exact map_zero φ

lemma admissible_family_coefficient_at_one_is_one : branch_scalar O 1 = 1 := by
  rw [← hφ ⟨1, (one_mem O.1)⟩]
  exact map_one φ

lemma val_finset_sum_alt {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ branch_scalar O (∑ i ∈ s, f i) = ∑ i ∈ s, branch_scalar O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [admissible_family_coefficient_ring_hom_zero hφ, (zero_mem O.1)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add_valuation_ring_hom_properties_2 hφ h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma val_ne_zero_imp_ne_zero_alt {a : K} (h : branch_scalar O a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, admissible_family_coefficient_ring_hom_zero hφ])

lemma val_inv_alt {a : K} (ha : a ∈ O.1) (hi : a⁻¹ ∈ O.1) (h0 : branch_scalar O a ≠ 0) :
    branch_scalar O a⁻¹ = (branch_scalar O a)⁻¹ := by
  have h1 : branch_scalar O a * branch_scalar O a⁻¹ = 1 := by
    rw [← val_mul_valuation_ring_hom_properties_2 hφ ha hi, mul_inv_cancel₀ (val_ne_zero_imp_ne_zero_alt hφ h0), admissible_family_coefficient_at_one_is_one hφ]
  exact eq_inv_of_mul_eq_one_right h1

lemma eval_preserved_under_val (hc : ∀ c : F, branch_scalar O (algebraMap F K c) = c) (G : F[X][X]) {a b : K}
    (ha : a ∈ O.1) (hb : b ∈ O.1) (h : G.eval₂ (aeval a : F[X] →ₐ[F] K).toRingHom b = 0) :
    G.evalEval (branch_scalar O a) (branch_scalar O b) = 0 := by
  let ι : F →+* O.1 :=
    { toFun := fun c => ⟨algebraMap F K c, O.2.1 c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun c d => Subtype.ext (map_mul _ c d)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun c d => Subtype.ext (map_add _ c d) }
  let h₁ : F[X] →+* O.1 := eval₂RingHom ι ⟨a, ha⟩
  have hK : O.1.subtype.comp h₁ = (aeval a : F[X] →ₐ[F] K).toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · simp [h₁, ι]
    · simp [h₁]
  have hF : φ.comp h₁ = (aeval (branch_scalar O a) : F[X] →ₐ[F] F).toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, h₁, coe_eval₂RingHom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      rw [hφ]
      exact hc c
    · simp only [RingHom.comp_apply, h₁, coe_eval₂RingHom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      exact hφ _
  have h0 : G.eval₂ h₁ ⟨b, hb⟩ = 0 := by
    apply Subtype.ext
    have := hom_eval₂ G h₁ O.1.subtype ⟨b, hb⟩
    rw [hK] at this
    simpa using this.trans h
  have := hom_eval₂ G h₁ φ ⟨b, hb⟩
  rw [h0, map_zero, hF, hφ] at this
  rw [bivariate_eval_derivation.evalEval_eq_eval]
  exact this.symm
lemma valuation_pow_valuation_ring_hom_properties_2 {a : K} (ha : a ∈ O.1) (n : ℕ) : branch_scalar O (a ^ n) = branch_scalar O a ^ n := by
  induction n with
  | zero => simp [admissible_family_coefficient_at_one_is_one hφ]
  | succ n ih => rw [pow_succ, val_mul_valuation_ring_hom_properties_2 hφ (pow_mem ha n) ha, ih, pow_succ]
end rational_value_counting_bound

end valuation_ring_hom_properties_3
end valuation_height_bounds_3.heights_valuations_kahler
