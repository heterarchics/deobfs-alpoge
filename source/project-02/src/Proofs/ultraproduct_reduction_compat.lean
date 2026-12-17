import Proofs.valuation_derivation_data

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

namespace ultraproduct_reduction_compatibility

theorem map_eq_iff_x {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : ultraproduct_ring_homomorphism 𝒰 ℓ) {w w' : ∀ k, L k} : ℓ w = ℓ w' ↔ ∀ᶠ k in 𝒰, w k = w' k := by
  rw [← sub_eq_zero, ← map_sub, h.2]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem map_ne_zero_2 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : ultraproduct_ring_homomorphism 𝒰 ℓ) {n : ℕ} {A : ∀ k, Fin n → L k} (hA : ∀ k, A k ≠ 0) : (fun i => ℓ fun k => A k i) ≠ 0 := by
  intro e
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => (h.2 _).1 (congrFun e i)).exists
  exact hA k (funext hk)

variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem floor_div_unique (h : stalk_eval_at_point q f a) (h' : stalk_eval_at_point q f b) : a = b := by
  obtain ⟨φ, f1, -⟩ := (pole_instance.stalk_specialization _ _ q).1
  exact ((f1 _ _).1 h).2.symm.trans ((f1 _ _).1 h').2

theorem ex (h : f ∈ stalk_image_subring (derivative_region q)) : ∃ a, stalk_eval_at_point q f a := by
  obtain ⟨φ, f1, -⟩ := (pole_instance.stalk_specialization _ _ q).1
  exact ⟨_, (f1 _ _).2 ⟨h, rfl⟩⟩

theorem mem_3 (h : stalk_eval_at_point q f a) : f ∈ stalk_image_subring (derivative_region q) := by
  obtain ⟨φ, f1, -⟩ := (pole_instance.stalk_specialization _ _ q).1
  exact ((f1 _ _).1 h).1

theorem nonzero_iff (h : stalk_eval_at_point q f a) : a ≠ 0 ↔ regular_and_invertible (derivative_region q) f := by
  obtain ⟨φ, f1, f2⟩ := (pole_instance.stalk_specialization _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  exact f2 _

theorem mul (h : stalk_eval_at_point q f a) (h' : stalk_eval_at_point q g b) : stalk_eval_at_point q (f * g) (a * b) := by
  obtain ⟨φ, f1, -⟩ := (pole_instance.stalk_specialization _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨mul_mem m m', map_mul φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem add (h : stalk_eval_at_point q f a) (h' : stalk_eval_at_point q g b) : stalk_eval_at_point q (f + g) (a + b) := by
  obtain ⟨φ, f1, -⟩ := (pole_instance.stalk_specialization _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨add_mem m m', map_add φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem multiset_nil : stalk_eval_at_point q 1 1 := by
  obtain ⟨φ, f1, -⟩ := (pole_instance.stalk_specialization _ _ q).1
  exact (f1 _ _).2 ⟨one_mem _, map_one φ⟩

theorem pow (h : stalk_eval_at_point q f a) (n : ℕ) : stalk_eval_at_point q (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using multiset_nil
  | succ n ih => simpa [pow_succ] using mul ih h

theorem one_inv_x (h : stalk_eval_at_point q f a) (h0 : a ≠ 0) : stalk_eval_at_point q f⁻¹ a⁻¹ := by
  obtain ⟨pair_zero_eq_encode_decode_state, -, m⟩ := (nonzero_iff h).1 h0
  obtain ⟨b, hb⟩ := ex m
  have := mul h hb
  rw [mul_inv_cancel₀ pair_zero_eq_encode_decode_state] at this
  rwa [← eq_inv_of_mul_eq_one_right (floor_div_unique this multiset_nil)]

variable {y z : X}

theorem mul_closed_ultraproduct_reduction_compatibility (h : regular_and_invertible y f) (h' : regular_and_invertible y g) : regular_and_invertible y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, mul_inv f g ▸ mul_mem h.2.2 h'.2.2⟩

theorem inv_closed_ultraproduct_reduction_compatibility (h : regular_and_invertible y f) : regular_and_invertible y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, (inv_inv f).symm ▸ h.2.1⟩

theorem transfer_along_morphism (s : z ⤳ y) (h : regular_and_invertible y f) : regular_and_invertible z f :=
  ⟨h.1, (pole_instance.val_ring_axioms X).2.1 y z s h.2.1, (pole_instance.val_ring_axioms X).2.1 y z s h.2.2⟩

end ultraproduct_reduction_compatibility

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
