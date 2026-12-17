module
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.height_and_valuation_bounds
open bounded_height_framework.V MvPolynomial

variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

theorem val_agrees_with_phi_height_bound_roth_theorem_2 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem ring_hom_preserves_one_discriminant_height_main : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (one_mem _)]
  exact map_one z.φ

theorem valuation_zero_at_zero_valuation_residue_field_approximation : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (zero_mem _)]
  exact map_zero z.φ

theorem val_add_height_bound_valuation_framework {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, val_agrees_with_phi_height_bound_roth_theorem_2 z (add_mem hx hy), ← map_add]
  rfl

theorem valuation_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, val_agrees_with_phi_height_bound_roth_theorem_2 z (mul_mem hx hy), ← map_mul]
  rfl

theorem val_sum_on_A {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∑ a ∈ s, f a) ∈ z.A ∧ z.val (∑ a ∈ s, f a) = ∑ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simpa using valuation_zero_at_zero_valuation_residue_field_approximation z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h1 h2, by rw [val_add_height_bound_valuation_framework z h1 h2, h3]⟩

theorem val_preserves_finite_product {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∏ a ∈ s, f a) ∈ z.A ∧ z.val (∏ a ∈ s, f a) = ∏ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨one_mem _, by simpa using ring_hom_preserves_one_discriminant_height_main z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨mul_mem h1 h2, by rw [valuation_val_mul z h1 h2, h3]⟩

theorem ring_hom_invertible_nonzero {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← ring_hom_preserves_one_discriminant_height_main z, ← mul_inv_cancel₀ h0, valuation_val_mul z hx hx', h, zero_mul] : (1 : F) = 0)

theorem embedding_commutes_with_rational_function {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (hxy : x / y ∈ z.A) (hy0 : z.val y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  have h_valued_nonzero : y ≠ 0 := fun h => hy0 (by rw [h, valuation_zero_at_zero_valuation_residue_field_approximation])
  rw [eq_div_iff hy0, ← valuation_val_mul z hxy hy, div_mul_cancel₀ _ h_valued_nonzero]

variable {k : Type} [Field k] [Algebra k K]

def ring_hom_of_val (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

theorem ring_hom_of_val_apply (hk : ∀ c : k, algebraMap k K c ∈ z.A) (c : k) :
    ring_hom_of_val z hk c = z.val (algebraMap k K c) := (val_agrees_with_phi_height_bound_roth_theorem_2 z (hk c)).symm

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 (hk : ∀ c : k, algebraMap k K c ∈ z.A) {σ : Type} (w : σ → K) (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial σ k) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = eval₂ (ring_hom_of_val z hk) (fun l => z.val (w l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [ring_hom_of_val_apply] using hk a
  | add p q hp hq =>
    rw [map_add, eval₂_add]
    exact ⟨add_mem hp.1 hq.1, by rw [val_add_height_bound_valuation_framework z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p l hp =>
    rw [map_mul, eval₂_mul, aeval_X, eval₂_X]
    exact ⟨mul_mem hp.1 (hw l), by rw [valuation_val_mul z hp.1 (hw l), hp.2]⟩

end valuation_height_bounds_3.derivation_height_main.height_and_valuation_bounds
