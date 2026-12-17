import Proofs.schneider_transcendence_height
import Proofs.valuation_ring_hom_props
import Proofs.homogenization_fraction_rep

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module Height

namespace bounded_height_framework.schneider_transcendence_height.transcendence_basis_valuation_composition

open bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties

section valuation_subring_existence_valuation_module_main_theorems

variable {K F E : Type} [Field K] [Field F] [Field E]

theorem val_at_zero_is_zero (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (zero_mem _)]
  exact map_zero z.φ

theorem val_neg' (z : pointed_stalk_hom K F) {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [eq_neg_iff_add_eq_zero, ← val_add_height_bound_valuation_framework z (neg_mem ha) ha, neg_add_cancel, val_at_zero_is_zero]

def valuation_ring_intersection_transcendence_basis_valuation_composition (π : pointed_stalk_hom F E) (s : pointed_stalk_hom K F) : Subring K where
  carrier := {a | a ∈ s.A ∧ s.val a ∈ π.A}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [valuation_val_mul s ha.1 hb.1]; exact mul_mem ha.2 hb.2⟩
  one_mem' := ⟨one_mem _, by rw [ring_hom_preserves_one_discriminant_height_main]; exact one_mem _⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [val_add_height_bound_valuation_framework s ha.1 hb.1]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, by rw [val_at_zero_is_zero]; exact zero_mem _⟩
  neg_mem' {a} ha := ⟨neg_mem ha.1, by rw [val_neg' s ha.1]; exact neg_mem ha.2⟩

def comp (π : pointed_stalk_hom F E) (s : pointed_stalk_hom K F) : pointed_stalk_hom K E where
  A := valuation_ring_intersection_transcendence_basis_valuation_composition π s
  φ := { toFun := fun a => π.val (s.val a)
         map_one' := by simp only [OneMemClass.coe_one, ring_hom_preserves_one_discriminant_height_main]
         map_mul' := fun a b => by
           simp only [MulMemClass.coe_mul]
           rw [valuation_val_mul s a.2.1 b.2.1, valuation_val_mul π a.2.2 b.2.2]
         map_zero' := by simp only [ZeroMemClass.coe_zero, val_at_zero_is_zero]
         map_add' := fun a b => by
           simp only [AddMemClass.coe_add]
           rw [val_add_height_bound_valuation_framework s a.2.1 b.2.1, val_add_height_bound_valuation_framework π a.2.2 b.2.2] }


theorem valuation_val_eq_zero_of_not_mem (z : pointed_stalk_hom K F) {a : K} (ha : a ∉ z.A) : z.val a = 0 := by
  simp [pointed_stalk_hom.val, ha]

theorem valuation_val_intCast (z : pointed_stalk_hom K F) (n : ℤ) : z.val (n : K) = n := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (intCast_mem _ n)]
  exact map_intCast z.φ n

theorem comp_domain_mem_iff {π : pointed_stalk_hom F E} {s : pointed_stalk_hom K F} {a : K} : a ∈ (comp π s).A ↔ a ∈ s.A ∧ s.val a ∈ π.A := Iff.rfl

theorem comp_val_apply (π : pointed_stalk_hom F E) (s : pointed_stalk_hom K F) (a : K) : (comp π s).val a = π.val (s.val a) := by
  by_cases ha : a ∈ s.A
  · by_cases hb : s.val a ∈ π.A
    · rw [val_agrees_with_phi_height_bound_roth_theorem_2 (comp π s) (comp_domain_mem_iff.2 ⟨ha, hb⟩)]
      rfl
    · rw [valuation_val_eq_zero_of_not_mem (comp π s) (fun h => hb (comp_domain_mem_iff.1 h).2), valuation_val_eq_zero_of_not_mem π hb]
  · rw [valuation_val_eq_zero_of_not_mem (comp π s) (fun h => ha (comp_domain_mem_iff.1 h).1), valuation_val_eq_zero_of_not_mem s ha, val_at_zero_is_zero]

theorem comp_valuation_unit_or_zero {π : pointed_stalk_hom F E} (hπ : dominates_or_invertible π) {s : pointed_stalk_hom K F} {a : K} (ha : a ∈ s.A) (ha' : a⁻¹ ∈ s.A) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  rcases hπ (s.val a) with h | ⟨h1, h2⟩
  · exact Or.inl (comp_domain_mem_iff.2 ⟨ha, h⟩)
  · right
    have frame_derivative_formula : s.val a⁻¹ = (s.val a)⁻¹ := val_inverse s ha ha'
    exact ⟨comp_domain_mem_iff.2 ⟨ha', frame_derivative_formula ▸ h1⟩, by rw [comp_val_apply, frame_derivative_formula, h2]⟩

theorem comp_valuation_rational_mem [CharZero E] {k : Type} [Field k] [Algebra k K] [Algebra k F] {π : pointed_stalk_hom F E}
    (hπ : dominates_or_invertible π) {s : pointed_stalk_hom K F} (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (q : ℚ) :
    (q : K) ∈ (comp π s).A := by
  have hq : (q : K) = algebraMap k K (q : k) := (map_ratCast (algebraMap k K) q).symm
  have hmem : (q : K) ∈ s.A := hq ▸ algebraMap_mem_A s hk (q : k)
  refine comp_domain_mem_iff.2 ⟨hmem, ?_⟩
  rw [hq, hk, map_ratCast]
  rcases hπ ((q.den : ℕ) : F)⁻¹ with h | ⟨h1, h2⟩
  · rw [Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem _ _) h
  · exfalso
    rw [inv_inv] at h1 h2
    rw [show (((q.den : ℕ) : F)) = ((q.den : ℤ) : F) by push_cast; rfl] at h2
    have := valuation_val_intCast π (q.den : ℤ)
    rw [h2] at this
    exact (Nat.cast_ne_zero.2 q.den_nz) (by exact_mod_cast this.symm)

theorem comp_valuation_aeval_homogeneous {k : Type} [Field k] [Algebra k K] [Algebra k F] {M : ℕ} (s : pointed_stalk_hom K F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (x : Fin (M + 1) → K) (y : Fin (M + 1) → F)
    (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : aeval x Q ∈ s.A ∧ aeval y Q = y 0 ^ n * s.val (aeval x Q) := by
  obtain ⟨hmem, complex_sign_to_zmod2⟩ := valuation_aeval_commutes_parametrized_height_bounds_2 s hk x (fun i => (hx i).1) Q
  refine ⟨hmem, ?_⟩
  have hy : y = fun i => y 0 * s.val (x i) := funext fun i => (hx i).2
  rw [complex_sign_to_zmod2]
  conv_lhs => rw [hy]
  exact homogenization_and_fraction_representation.aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling hQ _ _

end valuation_subring_existence_valuation_module_main_theorems

end bounded_height_framework.schneider_transcendence_height.transcendence_basis_valuation_composition
