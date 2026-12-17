module
public import Proofs.ultrafilter_height_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open NumberField Module diophantine_approximation_height_bounds Filter

section Slow
variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private lemma eventually_le_linear (left_kernel_of_one_minus_eps : Tendsto J U atTop) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, C ≤ ε * J i := by
  filter_upwards [left_kernel_of_one_minus_eps.eventually_ge_atTop (C / ε)] with i hi
  calc C = ε * (C / ε) := by field_simp
    _ ≤ ε * J i := mul_le_mul_of_nonneg_left hi hε.le

private lemma integral_closure_add_ultrafilter_height_main_assembly (height : good_curve_structure) (left_kernel_of_one_minus_eps : Tendsto J U atTop) (𝔸 : ultrafilter_limit_field_structure U J F) {x y : 𝔸.L}
    (hx : 𝔸.height_bound_algebraic_independence x) (hy : 𝔸.height_bound_algebraic_independence y) : 𝔸.height_bound_algebraic_independence (x + y) := by
  intro ε hε
  filter_upwards [hx (ε / 3) (by positivity), hy (ε / 3) (by positivity), 𝔸.val_add x y,
    eventually_le_linear left_kernel_of_one_minus_eps 1 (show 0 < ε / 3 by positivity)] with i h₁ h₂ h₃ h₄
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.1
  linarith

private lemma integral_closure_mul_ultrafilter_height_main_assembly (height : good_curve_structure) (𝔸 : ultrafilter_limit_field_structure U J F) {x y : 𝔸.L}
    (hx : 𝔸.height_bound_algebraic_independence x) (hy : 𝔸.height_bound_algebraic_independence y) : 𝔸.height_bound_algebraic_independence (x * y) := by
  intro ε hε
  filter_upwards [hx (ε / 2) (by positivity), hy (ε / 2) (by positivity), 𝔸.val_mul x y]
    with i h₁ h₂ h₃
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.2.1
  linarith

private lemma integral_closure_neg (height : good_curve_structure) (value : ultrafilter_limit_field_axioms) (𝔸 : ultrafilter_limit_field_structure U J F) {x : 𝔸.L}
    (hx : 𝔸.height_bound_algebraic_independence x) : 𝔸.height_bound_algebraic_independence (-x) := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.1]
  exact h₁

private lemma integral_closure_inv (height : good_curve_structure) (value : ultrafilter_limit_field_axioms) (𝔸 : ultrafilter_limit_field_structure U J F) {x : 𝔸.L}
    (hx : 𝔸.height_bound_algebraic_independence x) : 𝔸.height_bound_algebraic_independence x⁻¹ := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.2]
  exact h₁

private lemma integral_closure_rat (height : good_curve_structure) (value : ultrafilter_limit_field_axioms) (left_kernel_of_one_minus_eps : Tendsto J U atTop)
    (𝔸 : ultrafilter_limit_field_structure U J F) (q : ℚ) : 𝔸.height_bound_algebraic_independence (q : 𝔸.L) := by
  intro ε hε
  obtain ⟨C, hC⟩ := height.2 q
  filter_upwards [(value U J F 𝔸).1 q, eventually_le_linear left_kernel_of_one_minus_eps C hε] with i h₁ h₂
  rw [h₁]
  exact (hC (F i)).trans h₂

end Slow

theorem height_value_implies_main_result : height_value_implies_main := by
  intro height value U J F _ _ 𝔸 left_kernel_of_one_minus_eps
  refine ⟨{ carrier := {x | 𝔸.height_bound_algebraic_independence x}
            mul_mem' := fun hx hy => integral_closure_mul_ultrafilter_height_main_assembly height 𝔸 hx hy
            one_mem' := by simpa using integral_closure_rat height value left_kernel_of_one_minus_eps 𝔸 1
            add_mem' := fun hx hy => integral_closure_add_ultrafilter_height_main_assembly height left_kernel_of_one_minus_eps 𝔸 hx hy
            zero_mem' := by simpa using integral_closure_rat height value left_kernel_of_one_minus_eps 𝔸 0
            algebraMap_mem' := fun q => by
              rw [eq_ratCast (algebraMap ℚ 𝔸.L) q]
              exact integral_closure_rat height value left_kernel_of_one_minus_eps 𝔸 q
            inv_mem' := fun _ hx => integral_closure_inv height value 𝔸 hx }, fun _ => Iff.rfl⟩

end bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
