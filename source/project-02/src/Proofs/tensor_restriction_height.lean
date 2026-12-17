module

public import Proofs.augmented_labeling

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
open Flat (eval_subst_valuation)

def label_set (L : Type) [DecidableEq L] : Finset (augmented_label L) := {.o, .z}

theorem o_in_label_set {L : Type} [DecidableEq L] : augmented_label.o ∈ label_set L := by simp [label_set]

theorem weighted_labeling_data.height_lower_bound_flat_instance_coproduct_construction (H : weighted_labeling_data) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) : h ≤ eval_subst_valuation fun v : label_set H.L => H.var_selector h s v :=
  (dist_zero_point_eq_t hh).ge.trans (dist_bounded_by_diameter (fun v : label_set H.L => H.var_selector h s v) ⟨.o, o_in_label_set⟩ ⟨.z, by simp [label_set]⟩)

theorem weighted_labeling_data.height_upper_bound_flat_instance_coproduct_construction (H : weighted_labeling_data) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    eval_subst_valuation (H.var_selector h s) ≤ s + Real.pi * R := by
  refine length_bound_via_parameterized_points _ (hh.trans hs) hR ?_
  rintro (_ | _ | _ | l)
  exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, hs⟩, rfl⟩, .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩, .inl (hd l)]

namespace bounded_val_structure
variable {H : weighted_labeling_data} {K : Type} [Fintype K] {A B C : bounded_val_structure H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : bounded_val_structure H K) (F : Flat) (h s G : ℝ) : ℝ := (A.flat_instance_construction h s).ex F G

theorem approximation_data_structure_inner_product_convergence.ex_upper_bound_probabilistic_independence_bounds_2 (hr : A.approximation_data_structure_inner_product_convergence B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G := (hr.mapped_sub h s).ex_upper_bound_probabilistic_independence_bounds_2 F hG

open Classical in
@[reducible] def step_indicator_diff_orthogonal_pair_lattice_steps (A : bounded_val_structure H K) (p : A.O → A.Z → Prop) : bounded_val_structure H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem restrict_tensor_exterior_bound (A : bounded_val_structure H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ) (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.step_indicator_diff_orthogonal_pair_lattice_steps fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, (A.flat_instance_construction h s).X v → ℕ := augmented_label.rec α β (fun _ => 0) fun _ _ => 0
  have hg : ∀ x : ∀ v, (A.flat_instance_construction h s).X v, ∑ v, g v (x v) = α (x .o) + β (x .z) := fun x => by
    rw [augmented_label.sum_eq]
    simp [g]
  have := (degree_truncation_preserves_property (A.flat_instance_construction h s) g e fun x hx => hg x ▸ he _ _ _ _ hx).ex_upper_bound_probabilistic_independence_bounds_2 F hG
  simp only [hg] at this
  convert this using 1
  refine congrArg (fun T => ((A.flat_instance_construction h s).flat_set_T T).ex F G) (funext fun x => ?_)
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

def approximation_step_frobenius_approximation_convergence (A B : bounded_val_structure H K) (h s : ℝ) : ∀ v, ((A ⊞ B).flat_instance_construction h s).X v → Bool :=
  augmented_label.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem sum_left_projection_valid (A B : bounded_val_structure H K) (h s : ℝ) : ((A ⊞ B).flat_instance_construction h s).consistent_coloring (label_set H.L) (approximation_step_frobenius_approximation_convergence A B h s) := by
  intro x hx
  obtain ⟨a, b, k, x, rfl⟩ := augmented_label.augmented_label_family_surjective x
  have hab : a.isLeft = b.isLeft := by
    rcases a with a | a <;> rcases b with b | b <;> first | rfl | exact absurd rfl hx
  intro u hu v frame_derivative_formula
  simp only [label_set, mem_insert, mem_singleton] at hu frame_derivative_formula
  rcases hu with rfl | rfl <;> rcases frame_derivative_formula with rfl | rfl
  exacts [rfl, hab, hab.symm, rfl]

omit [Fintype K] in
theorem left_component_dominates_A (A B : bounded_val_structure H K) : A.approximation_data_structure_inner_product_convergence ((A ⊞ B).step_indicator_diff_orthogonal_pair_lattice_steps fun a _ => a.isLeft = true) :=
  .approx_intro .inl .inl (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem right_component_dominates_B (A B : bounded_val_structure H K) : B.approximation_data_structure_inner_product_convergence ((A ⊞ B).step_indicator_diff_orthogonal_pair_lattice_steps fun a _ => a.isLeft = false) :=
  .approx_intro .inr .inr (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem left_restriction_dominates_A (A B : bounded_val_structure H K) : ((A ⊞ B).step_indicator_diff_orthogonal_pair_lattice_steps fun a _ => a.isLeft = true).approximation_data_structure_inner_product_convergence A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = a then 1 else 0) 0, Sum.elim (fun b b' => if b' = b then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl
    · exact absurd rfl h

omit [Fintype K] in
theorem right_restriction_dominates_B (A B : bounded_val_structure H K) : ((A ⊞ B).step_indicator_diff_orthogonal_pair_lattice_steps fun a _ => a.isLeft = false).approximation_data_structure_inner_product_convergence B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a' = a then 1 else 0, Sum.elim 0 fun b b' => if b' = b then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

theorem exterior_measure_sum_subadditive (A B : bounded_val_structure H K) (hG : 0 < G) (hV : eval_subst_valuation (H.var_selector h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  let T : Bool → (∀ v, ((A ⊞ B).flat_instance_construction h s).X v) → ℚ := fun c =>
    (((A ⊞ B).step_indicator_diff_orthogonal_pair_lattice_steps fun a _ => a.isLeft = c).flat_instance_construction h s).T
  have hT : ∑ c, T c = ((A ⊞ B).flat_instance_construction h s).T := by
    funext x
    rw [Fintype.sum_bool]
    cases hx : (x .o).isLeft <;> simp [T, hx]
  have := flat_instance_indexed_norm_entropy_fiber.ex_subadditive_over_sum F ((A ⊞ B).flat_instance_construction h s) T hG hV
  rw [hT, Fintype.sum_bool] at this
  exact this.trans (add_le_add ((left_restriction_dominates_A A B).ex_upper_bound_probabilistic_independence_bounds_2 F hG) ((right_restriction_dominates_B A B).ex_upper_bound_probabilistic_independence_bounds_2 F hG))

theorem exterior_measure_sum_superadditive (A B : bounded_val_structure H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have := flat_instance_indexed_norm_entropy_fiber.fiber_entropy_bound F ((A ⊞ B).flat_instance_construction h s) (label_set H.L) (approximation_step_frobenius_approximation_convergence A B h s) (sum_left_projection_valid A B h s) o_in_label_set hG
    (hh.trans (H.height_lower_bound_flat_instance_coproduct_construction (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at this
  exact (add_le_add ((left_component_dominates_A A B).ex_upper_bound_probabilistic_independence_bounds_2 F hG) ((right_component_dominates_B A B).ex_upper_bound_probabilistic_independence_bounds_2 F hG)).trans this

def Le (F : Flat) (h s G c : ℝ) (A B : bounded_val_structure H K) : Prop := ∀ Z : bounded_val_structure H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem approximation_data_structure_inner_product_convergence.le (hr : A.approximation_data_structure_inner_product_convergence B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact (hr.Le_add_right Z).ex_upper_bound_probabilistic_independence_bounds_2 F hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) : Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.Le_of_dominating_right (h₁ : Le F h s G c A B) (h₂ : B.approximation_data_structure_inner_product_convergence C) (hc : 0 ≤ c) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [mul_one] using h₁.trans (h₂.le hG) hc

theorem approximation_data_structure_inner_product_convergence.Le_of_dominating_left (h₁ : A.approximation_data_structure_inner_product_convergence B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [one_mul] using (h₁.le hG).trans h₂ zero_le_one

theorem Le.Le_add_right (h₁ : Le F h s G c A B) (C : bounded_val_structure H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  ((approx_add_assoc_left A C Z).ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans ((h₁ _).trans (mul_le_mul_of_nonneg_left ((approx_add_assoc_right B C Z).ex_upper_bound_probabilistic_independence_bounds_2 F hG) hc))

theorem Le.le_add_left_2 (h₁ : Le F h s G c A B) (C : bounded_val_structure H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (approx_add_comm C A).Le_of_dominating_left ((h₁.Le_add_right C hc hG).Le_of_dominating_right (approx_add_comm B C) hc hG) hG

end bounded_val_structure
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
